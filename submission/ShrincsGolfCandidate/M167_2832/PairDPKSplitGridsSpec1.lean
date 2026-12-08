import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsSpec0

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalCert
open ShrincsGolfCandidate.M167_2832.PairDPLocalData
open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
open ShrincsGolfCandidate.M167_2832.PairDPKSplitData
open ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
open scoped BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000
set_option linter.constructorNameAsVariable false

section ClassicalKSplitCert
attribute [local instance] Classical.decEq Classical.propDecidable

/-! ### 4. Exact Mathematical Semantics of Pure-`Nat` Kernel Evaluators (`evalDs0Nat..evalDs3Nat`) -/

abbrev cwsOf (is0 : Bool) : List (Nat × Nat × Nat × Nat × Nat) :=
  if is0 then cws0Lit else cwsMLit

abbrev cwsByE0Of (is0 : Bool) : List (List (Nat × Nat × Nat × Nat × Nat)) :=
  if is0 then cws0ByE0Lit else cwsMByE0Lit

abbrev coords5 (t : Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1)

abbrev cwTuple {is0 : Bool} (w : ValidCW (shOf is0)) : Nat × Nat × Nat × Nat :=
  (cwCoord w f40, cwCoord w f41, cwCoord w f42, cwCoord w f43)

noncomputable abbrev cwTupleR {is0 : Bool} (r : RankOf is0) : Nat × Nat × Nat × Nat :=
  cwTuple (rWordOf is0 r)

theorem cwsOf_coords_nodup (is0 : Bool) : ((cwsOf is0).map coords5).Nodup := by
  cases is0; exact cwsMLit_props.1; exact cws0Lit_props.1

theorem cwsOf_nodup (is0 : Bool) : (cwsOf is0).Nodup :=
  List.Nodup.of_map coords5 (cwsOf_coords_nodup is0)

theorem cwsOf_wt_sum (is0 : Bool) : ((cwsOf is0).map fun w => w.2.2.2.2).sum = NOf is0 := by
  cases is0; exact cwsMLit_props.2.1; exact cws0Lit_props.2.1

theorem cwsOf_mem_bounds (is0 : Bool) {t : Nat × Nat × Nat × Nat × Nat} (ht : t ∈ cwsOf is0) :
    t.1 < D0Of is0 ∧ t.2.1 < D1Of is0 ∧ t.2.2.1 < D2Of is0 ∧ t.2.2.2.1 < D3Of is0 ∧
    t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 = EOf is0 ∧
    t.2.2.2.2 = getGrid4 (wGridOf is0) t.1 t.2.1 t.2.2.1 t.2.2.2.1 := by
  cases is0
  · exact of_decide_eq_true (List.all_eq_true.mp cwsMLit_props.2.2 t ht)
  · exact of_decide_eq_true (List.all_eq_true.mp cws0Lit_props.2.2 t ht)

theorem cwsByE0Of_eq (is0 : Bool) :
    cwsByE0Of is0 = (List.range 7).map (fun e0 => (cwsOf is0).filter (fun w => w.1 == e0)) := by
  have h := cws_lit_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  cases is0
  · exact h.2
  · exact h.1.2

theorem sum_rank_eq_cws (is0 : Bool) (f : Nat × Nat × Nat × Nat → Nat) :
    (∑ r : RankOf is0, f (cwTupleR r)) =
      ((cwsOf is0).map fun t => t.2.2.2.2 * f (coords5 t)).sum := by
  have hc := shOf_caps_eq is0
  let gridW (w : ValidCW (shOf is0)) : Nat :=
    getGrid4 (wGridOf is0) (cwCoord w f40) (cwCoord w f41) (cwCoord w f42) (cwCoord w f43)
  have hfib_sum (g : ValidCW (shOf is0) → Nat) :
      (∑ r : RankOf is0, g (rWordOf is0 r)) = ∑ w : ValidCW (shOf is0), gridW w * g w := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := rWordOf is0) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hc1 : ∑ r ∈ Finset.univ.filter (fun r : RankOf is0 => rWordOf is0 r = w), g (rWordOf is0 r) =
        ∑ _r ∈ Finset.univ.filter (fun r : RankOf is0 => rWordOf is0 r = w), g w :=
      Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rw [hc1, Finset.sum_const, smul_eq_mul, rWordOf_fiber_eq_grid is0 w]
  let ofT (t : Nat × Nat × Nat × Nat × Nat) (ht : t ∈ cwsOf is0) : ValidCW (shOf is0) :=
    have hb := cwsOf_mem_bounds is0 ht
    ⟨fun i => ⟨match i.val with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2.1, by
      rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by rw [shOf_m] at hiv; exact hiv
      rw [shOf_E]; interval_cases iv <;> (simp only; change _ < EOf is0 + 1; omega)⟩,
     ⟨fun i => by
        rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := by rw [shOf_m] at hiv; exact hiv
        interval_cases iv
        · have := hc.1; change t.1 ≤ (shOf is0).caps ⟨0, _⟩; omega
        · have := hc.2.1; change t.2.1 ≤ (shOf is0).caps ⟨1, _⟩; omega
        · have := hc.2.2.1; change t.2.2.1 ≤ (shOf is0).caps ⟨2, _⟩; omega
        · have := hc.2.2.2; change t.2.2.2.1 ≤ (shOf is0).caps ⟨3, _⟩; omega,
      by
        have heq : ∑ i : Fin (shOf is0).m, (match i.val with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2.1) =
            ∑ i : Fin 4, (match i.val with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2.1) :=
          Fintype.sum_equiv (finCongr (shOf_m is0)) _ _ fun _ => rfl
        change ∑ i : Fin (shOf is0).m, _ = (shOf is0).E
        rw [heq, Fin.sum_univ_four, shOf_E]; norm_num; exact hb.2.2.2.2.1⟩⟩
  have hret : ∀ t (ht : t ∈ cwsOf is0), cwTuple (ofT t ht) = coords5 t := fun ⟨_, _, _, _, _⟩ _ => rfl
  let S : Finset (ValidCW (shOf is0)) :=
    (cwsOf is0).toFinset.attach.image fun t => ofT t.1 (List.mem_toFinset.mp t.2)
  have hinj : ∀ t1 ∈ (cwsOf is0).toFinset.attach, ∀ t2 ∈ (cwsOf is0).toFinset.attach,
      ofT t1.1 (List.mem_toFinset.mp t1.2) = ofT t2.1 (List.mem_toFinset.mp t2.2) → t1 = t2 := by
    intro t1 _ t2 _ heq
    apply Subtype.ext
    have h1 := congrArg cwTuple heq
    rw [hret t1.1 (List.mem_toFinset.mp t1.2), hret t2.1 (List.mem_toFinset.mp t2.2)] at h1
    have hb1 := (cwsOf_mem_bounds is0 (List.mem_toFinset.mp t1.2)).2.2.2.2.2
    have hb2 := (cwsOf_mem_bounds is0 (List.mem_toFinset.mp t2.2)).2.2.2.2.2
    rcases t1 with ⟨⟨a1, b1, c1, d1, w1⟩, _⟩
    rcases t2 with ⟨⟨a2, b2, c2, d2, w2⟩, _⟩
    simp only [coords5, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
    simp only at hb1 hb2
    simp only [Prod.mk.injEq, true_and]; exact hb1.trans hb2.symm
  have hsum_S (g : Nat × Nat × Nat × Nat → Nat) :
      (∑ w ∈ S, gridW w * g (cwTuple w)) = ((cwsOf is0).map fun t => t.2.2.2.2 * g (coords5 t)).sum := by
    rw [Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
    have hrew : ∑ t ∈ (cwsOf is0).toFinset.attach,
        gridW (ofT t.1 (List.mem_toFinset.mp t.2)) * g (cwTuple (ofT t.1 (List.mem_toFinset.mp t.2))) =
        ∑ t ∈ (cwsOf is0).toFinset.attach, t.1.2.2.2.2 * g (coords5 t.1) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hret t.1 (List.mem_toFinset.mp t.2)]
      have hb := (cwsOf_mem_bounds is0 (List.mem_toFinset.mp t.2)).2.2.2.2.2
      change getGrid4 (wGridOf is0) t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 * g (coords5 t.1) = _
      rw [← hb]
    rw [hrew, Finset.sum_attach (cwsOf is0).toFinset (fun t => t.2.2.2.2 * g (coords5 t)),
        List.sum_toFinset _ (cwsOf_nodup is0)]
  have htot_S : ∑ w ∈ S, gridW w = ∑ w : ValidCW (shOf is0), gridW w := by
    have h1 := hsum_S (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, cwsOf_wt_sum is0]
    have h2 := hfib_sum (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul, rankOf_card] at h2
    exact h2
  have hzero_out : ∀ w : ValidCW (shOf is0), w ∉ S → gridW w = 0 := by
    have hsd := Finset.sum_sdiff (Finset.subset_univ S) (f := gridW)
    have h0 : ∑ w ∈ Finset.univ \ S, gridW w = 0 := by omega
    intro w hw
    exact (Finset.sum_eq_zero_iff.mp h0) w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)
  rw [hfib_sum (fun w => f (cwTuple w)), ← hsum_S f]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun w _ hw => ?_
  rw [hzero_out w hw, Nat.zero_mul]

theorem list_map_if_eq_filter_sum {α : Type} (p : α → Bool) (f : α → Nat) (xs : List α) :
    (xs.map fun x => if p x = true then f x else 0).sum = ((xs.filter p).map f).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a
    · simp [hp, ih]
    · simp [hp, ih]

theorem sum_rank_filter_e0_eq (is0 : Bool) (e0 : Nat) (f : Nat × Nat × Nat × Nat → Nat) :
    (∑ r : RankOf is0, if cwCoordR r f40 = e0 then f (cwTupleR r) else 0) =
      (((cwsOf is0).filter (fun w => w.1 == e0)).map fun t => t.2.2.2.2 * f (coords5 t)).sum := by
  have h := sum_rank_eq_cws is0 (fun t => if (t.1 == e0) = true then f t else 0)
  have h1 : (∑ r : RankOf is0, if cwCoordR r f40 = e0 then f (cwTupleR r) else 0) =
      (∑ r : RankOf is0, if ((cwTupleR r).1 == e0) = true then f (cwTupleR r) else 0) :=
    Finset.sum_congr rfl fun r _ => by simp [beq_iff_eq]
  rw [h1, h]
  have h2 : ((cwsOf is0).map fun t => t.2.2.2.2 * if (t.1 == e0) = true then f (coords5 t) else 0).sum =
      ((cwsOf is0).map fun t => if (t.1 == e0) = true then t.2.2.2.2 * f (coords5 t) else 0).sum := by
    congr 1; apply List.map_congr_left; intro t _; split_ifs <;> simp
  rw [h2, list_map_if_eq_filter_sum]

theorem sum_rank_lt_e0_eq (is0 : Bool) (r0 : Nat) (f : RankOf is0 → Nat) :
    (∑ r : RankOf is0, if cwCoordR r f40 < r0 then f r else 0) =
      ∑ e0 ∈ Finset.range r0, ∑ r : RankOf is0, if cwCoordR r f40 = e0 then f r else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hlt : cwCoordR r f40 < r0
  · rw [if_pos hlt, Finset.sum_eq_single (cwCoordR r f40)]
    · rw [if_pos rfl]
    · intro b _ hne; exact if_neg (Ne.symm hne)
    · intro hmem; exact absurd (Finset.mem_range.mpr hlt) hmem
  · rw [if_neg hlt, Finset.sum_eq_zero]
    intro b hb; rw [Finset.mem_range] at hb; exact if_neg (by omega)

/-! #### 4a. Unified `TMath` Definition & `combineSides` / `zip_addVecN` Specs -/

def capD (is0 : Bool) (d : Fin 4) : Nat :=
  match d.val with | 0 => D0Of is0 | 1 => D1Of is0 | 2 => D2Of is0 | _ => D3Of is0

noncomputable def threshSide (is0 : Bool) (ds : Fin 4) (mu mh : Nat) (e : Fin 4 → Nat)
    (w : RankOf is0) (d : Fin 4) : Nat :=
  if d.val < ds.val then
    if (mu &&& (1 <<< d.val)) != 0 then e d else capD is0 d
  else
    if (mh &&& (1 <<< (d.val - ds.val))) != 0 then cwCoordR w d else capD is0 d

noncomputable def cVSide (is0 : Bool) (ds : Fin 4) (mu mh : Nat) (e : Fin 4 → Nat)
    (w : RankOf is0) : Nat :=
  let t := threshSide is0 ds mu mh e w
  getGrid4 (pfOf is0) (t f40) (t f41) (t f42) (t f43)

noncomputable def dOSide (is0 : Bool) (ds : Fin 4) (mu mh : Nat) (e : Fin 4 → Nat)
    (w : RankOf is0) : Nat :=
  let t := threshSide is0 ds mu mh e w
  ∑ d : Fin 4,
    if ds.val < d.val ∧ (mh &&& (1 <<< (d.val - ds.val))) = 0 then
      2 ^ (3 - d.val) *
        getGrid4 (pfOf is0)
          (if 0 < d.val then t f40 else D0Of is0)
          (if 1 < d.val then t f41 else D1Of is0)
          (if 2 < d.val then t f42 else D2Of is0)
          (if 3 < d.val then t f43 else D3Of is0)
    else 0

def c0Shared (is0 : Bool) (ds : Fin 4) (mu : Nat) (e : Fin 4 → Nat) : Nat :=
  let t (d : Fin 4) := if (mu &&& (1 <<< d.val)) != 0 then e d else capD is0 d
  ∑ d : Fin 4,
    if d.val < ds.val ∧ (mu &&& (1 <<< d.val)) = 0 then
      2 ^ (3 - d.val) *
        getGrid4 (pfOf is0)
          (if 0 < d.val then t f40 else D0Of is0)
          (if 1 < d.val then t f41 else D1Of is0)
          (if 2 < d.val then t f42 else D2Of is0)
          (if 3 < d.val then t f43 else D3Of is0)
    else 0

noncomputable def TMath (is0 : Bool) (ds : Fin 4) (mu m1h m2h v1 v2 o : Nat) : Nat :=
  let b1 := (m1h &&& 1) != 0
  let b2 := (m2h &&& 1) != 0
  ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
    let e (d : Fin 4) := max (cwCoordR w1 d) (cwCoordR w2 d)
    let cV1 := if b2 then 0 else cVSide is0 ds mu m1h e w1
    let cV2 := if b1 then 0 else cVSide is0 ds mu m2h e w2
    let cO := c0Shared is0 ds mu e +
              (if b2 then 0 else dOSide is0 ds mu m1h e w1) +
              (if b1 then 0 else dOSide is0 ds mu m2h e w2)
    cV1 ^ v1 * cV2 ^ v2 * cO ^ o

theorem combineSides_spec {A : Type*} [Fintype A]
    (P1 P2 : A → Prop) [DecidablePred P1] [DecidablePred P2]
    (fV1 fO1 fV2 fO2 : A → Nat) (b1 b2 : Bool)
    (v1 v2 oMax : Nat) (ho : oMax ≤ 6) (p1 p2 : Nat × List Nat)
    (hp1 : ¬ (b1 = true ∧ v2 > 0) →
      p1.1 = (Finset.univ.filter P1).card ∧ p1.2.length = oMax + 1 ∧
      ∀ k ≤ oMax, PairDPKSplitData.listGetN p1.2 k = ∑ w : A, if P1 w then fV1 w ^ v1 * fO1 w ^ k else 0)
    (hp2 : ¬ (b2 = true ∧ v1 > 0) →
      p2.1 = (Finset.univ.filter P2).card ∧ p2.2.length = oMax + 1 ∧
      ∀ k ≤ oMax, PairDPKSplitData.listGetN p2.2 k = ∑ w : A, if P2 w then fV2 w ^ v2 * fO2 w ^ k else 0) :
    (combineSides v1 v2 oMax p1 p2 b1 b2).length = oMax + 1 ∧
    ∀ r ≤ oMax, PairDPKSplitData.listGetN (combineSides v1 v2 oMax p1 p2 b1 b2) r =
      ∑ w1 : A, ∑ w2 : A,
        if P1 w1 ∧ P2 w2 then
          (if b2 then 0 else fV1 w1) ^ v1 * (if b1 then 0 else fV2 w2) ^ v2 *
          ((if b2 then 0 else fO1 w1) + (if b1 then 0 else fO2 w2)) ^ r
        else 0 := by
  unfold combineSides
  by_cases hkill : ((b2 && decide (v1 > 0)) || (b1 && decide (v2 > 0))) = true
  · rw [if_pos hkill]
    refine ⟨List.length_replicate, fun r hr => ?_⟩
    rw [splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega)]
    symm; refine Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun w2 _ => ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hkill
    by_cases hp : P1 w1 ∧ P2 w2
    · rw [if_pos hp]
      rcases hkill with ⟨hb2, hv1⟩ | ⟨hb1, hv2⟩
      · rw [hb2]; simp [zero_pow (by omega : v1 ≠ 0)]
      · rw [hb1]; simp [zero_pow (by omega : v2 ≠ 0)]
    · exact if_neg hp
  · rw [if_neg hkill]
    have hnot1 : ¬ (b1 = true ∧ v2 > 0) := fun h => hkill (by simp [h.1, h.2])
    have hnot2 : ¬ (b2 = true ∧ v1 > 0) := fun h => hkill (by simp [h.1, h.2])
    obtain ⟨hc1, hl1, hs1⟩ := hp1 hnot1
    obtain ⟨hc2, hl2, hs2⟩ := hp2 hnot2
    cases b1 <;> cases b2
    · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]
      have hbc := binomConvFast_spec oMax ho p1.2 p2.2 hl1 hl2
      refine ⟨hbc.1, fun r hr => ?_⟩
      rw [hbc.2 r hr]
      have hrew : ∀ k ∈ Finset.range (r + 1),
          r.choose k * PairDPKSplitData.listGetN p1.2 k * PairDPKSplitData.listGetN p2.2 (r - k) =
          ∑ w1 : A, ∑ w2 : A,
            if P1 w1 ∧ P2 w2 then
              r.choose k * (fV1 w1 ^ v1 * fO1 w1 ^ k) * (fV2 w2 ^ v2 * fO2 w2 ^ (r - k))
            else 0 := by
        intro k hk
        have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hs1 k (by omega), hs2 (r - k) (by omega)]
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w2 _ => ?_
        by_cases h1 : P1 w1 <;> by_cases h2 : P2 w2 <;> simp [h1, h2] <;> ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      by_cases hp : P1 w1 ∧ P2 w2
      · rw [if_pos hp]; simp only [if_pos hp]
        rw [add_pow]; simp only [Nat.cast_id]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · rw [if_neg hp]; simp [hp]
    · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]
      have hv1z : v1 = 0 := by have : ¬ v1 > 0 := fun h => hnot2 ⟨rfl, h⟩; omega
      refine ⟨by rw [scaleVecN_len, hl2], fun r hr => ?_⟩
      rw [scaleVecN_getN, hc1, hs2 r hr, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      by_cases h1 : P1 w1 <;> by_cases h2 : P2 w2 <;> simp [h1, h2, hv1z]
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      have hv2z : v2 = 0 := by have : ¬ v2 > 0 := fun h => hnot1 ⟨rfl, h⟩; omega
      refine ⟨by rw [scaleVecN_len, hl1], fun r hr => ?_⟩
      rw [scaleVecN_getN, hc2, hs1 r hr, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      by_cases h1 : P1 w1 <;> by_cases h2 : P2 w2 <;> simp [h1, h2, hv2z]
    · simp only [Bool.and_self, ↓reduceIte]
      have hv1z : v1 = 0 := by have : ¬ v1 > 0 := fun h => hnot2 ⟨rfl, h⟩; omega
      have hv2z : v2 = 0 := by have : ¬ v2 > 0 := fun h => hnot1 ⟨rfl, h⟩; omega
      refine ⟨by simp, fun r hr => ?_⟩
      cases r with
      | zero =>
        simp only [PairDPKSplitData.listGetN, pow_zero, hv1z, hv2z, mul_one]
        rw [hc1, hc2, Finset.card_filter, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w2 _ => ?_
        by_cases h1 : P1 w1 <;> by_cases h2 : P2 w2 <;> simp [h1, h2]
      | succ r' =>
        simp only [PairDPKSplitData.listGetN, hv1z, hv2z, pow_zero, mul_one, Nat.add_zero,
          zero_pow (Nat.succ_ne_zero r'), ite_self]
        rw [splitListGetN_eq, listGetN_replicate 0 oMax (by omega)]
        simp

theorem zip_addVecN_spec (n oMax : Nat) (acc step : List (List Nat))
    (ha : acc.length = n) (hs : step.length = n)
    (ha2 : ∀ x ∈ acc, x.length = oMax + 1) (hs2 : ∀ x ∈ step, x.length = oMax + 1) :
    ((List.zip acc step).map fun p => addVecN p.1 p.2).length = n ∧
    (∀ x ∈ (List.zip acc step).map (fun p => addVecN p.1 p.2), x.length = oMax + 1) ∧
    ∀ i < n, ∀ o ≤ oMax,
      PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] ((List.zip acc step).map fun p => addVecN p.1 p.2) i) o =
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] acc i) o +
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] step i) o := by
  have hlen : ((List.zip acc step).map fun p => addVecN p.1 p.2).length = n := by
    rw [List.length_map, List.length_zip, ha, hs, min_self]
  refine ⟨hlen, fun x hx => ?_, fun i hi o ho => ?_⟩
  · rcases List.mem_map.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
    have hm := List.of_mem_zip hab
    rw [addVecN_len a b ((ha2 a hm.1).trans (hs2 b hm.2).symm), ha2 a hm.1]
  · have hzip : ∀ (l1 l2 : List (List Nat)) (k : Nat), k < l1.length → k < l2.length →
        PairDPKSplitData.listGet [] ((List.zip l1 l2).map fun p => addVecN p.1 p.2) k =
          addVecN (PairDPKSplitData.listGet [] l1 k) (PairDPKSplitData.listGet [] l2 k) := by
      intro l1; induction l1 with
      | nil => intro l2 k hk _; simp at hk
      | cons a as ih =>
        intro l2 k hk1 hk2; cases l2 with
        | nil => simp at hk2
        | cons b bs =>
          cases k with
          | zero => rfl
          | succ k' => exact ih bs k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
    rw [hzip acc step i (by omega) (by omega)]
    have ha_i : (PairDPKSplitData.listGet [] acc i).length = oMax + 1 := by
      rw [splitListGet_eq]; exact ha2 _ (listGet_mem [] acc (i := i) (by omega))
    have hs_i : (PairDPKSplitData.listGet [] step i).length = oMax + 1 := by
      rw [splitListGet_eq]; exact hs2 _ (listGet_mem [] step (i := i) (by omega))
    exact addVecN_getN _ _ (ha_i.trans hs_i.symm) (by omega)

theorem pfOf_dims (is0 : Bool) :
    (pfOf is0).length = D0Of is0 + 1 ∧
    (∀ r0 ≤ D0Of is0, (PairDPLocalGrids.listGet [] (pfOf is0) r0).length = D1Of is0 + 1) ∧
    (∀ r0 ≤ D0Of is0, ∀ r1 ≤ D1Of is0,
      (PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) r0) r1).length = D2Of is0 + 1) ∧
    (∀ r0 ≤ D0Of is0, ∀ r1 ≤ D1Of is0, ∀ r2 ≤ D2Of is0,
      (PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) r0) r1) r2).length =
        D3Of is0 + 1) := by
  have h4 := (reg4_iff _ _ _ _ _).mp (reg4_pfOf is0)
  refine ⟨h4.1, fun r0 hr0 => ?_, fun r0 hr0 r1 hr1 => ?_, fun r0 hr0 r1 hr1 r2 hr2 => ?_⟩
  · exact ((reg3_iff _ _ _ _).mp (h4.2 _ (listGet_mem [] (pfOf is0) (i := r0) (by omega)))).1
  · have h3 := (reg3_iff _ _ _ _).mp (h4.2 _ (listGet_mem [] (pfOf is0) (i := r0) (by omega)))
    exact ((reg2_iff _ _ _).mp (h3.2 _ (listGet_mem [] _ (i := r1) (by omega)))).1
  · have h3 := (reg3_iff _ _ _ _).mp (h4.2 _ (listGet_mem [] (pfOf is0) (i := r0) (by omega)))
    have h2 := (reg2_iff _ _ _).mp (h3.2 _ (listGet_mem [] _ (i := r1) (by omega)))
    exact (reg1_iff _ _).mp (h2.2 _ (listGet_mem [] _ (i := r2) (by omega)))

/-! #### 4b. `evalDs0Nat_spec` -/

theorem evalDs0SideN_spec (is0 : Bool) (v oMax mh : Nat) (hmh : mh < 16) :
    let res := evalDs0SideN (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) (cwsOf is0) v oMax mh
    res.length = oMax + 1 ∧
    ∀ k ≤ oMax, PairDPKSplitData.listGetN res k =
      ∑ w : RankOf is0, cVSide is0 f40 0 mh (fun _ => 0) w ^ v * dOSide is0 f40 0 mh (fun _ => 0) w ^ k := by
  have hcV_eq (w : RankOf is0) :
      cVSide is0 f40 0 mh (fun _ => 0) w =
      getGrid4 (pfOf is0)
        (if (mh &&& 1) != 0 then cwCoordR w f40 else D0Of is0)
        (if (mh &&& 2) != 0 then cwCoordR w f41 else D1Of is0)
        (if (mh &&& 4) != 0 then cwCoordR w f42 else D2Of is0)
        (if (mh &&& 8) != 0 then cwCoordR w f43 else D3Of is0) := by
    unfold cVSide threshSide capD; rfl
  have hdO_eq (w : RankOf is0) :
      dOSide is0 f40 0 mh (fun _ => 0) w =
      (if (mh &&& 2) != 0 then 0 else
        4 * getGrid4 (pfOf is0) (if (mh &&& 1) != 0 then cwCoordR w f40 else D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0)) +
      (if (mh &&& 4) != 0 then 0 else
        2 * getGrid4 (pfOf is0) (if (mh &&& 1) != 0 then cwCoordR w f40 else D0Of is0)
          (if (mh &&& 2) != 0 then cwCoordR w f41 else D1Of is0) (D2Of is0) (D3Of is0)) +
      (if (mh &&& 8) != 0 then 0 else
        getGrid4 (pfOf is0) (if (mh &&& 1) != 0 then cwCoordR w f40 else D0Of is0)
          (if (mh &&& 2) != 0 then cwCoordR w f41 else D1Of is0)
          (if (mh &&& 4) != 0 then cwCoordR w f42 else D2Of is0) (D3Of is0)) := by
    unfold dOSide threshSide capD
    rw [Fin.sum_univ_four]
    have hb2 : (mh &&& 2) = 0 ↔ ((mh &&& 2) != 0) = false := by simp
    have hb4 : (mh &&& 4) = 0 ↔ ((mh &&& 4) != 0) = false := by simp
    have hb8 : (mh &&& 8) = 0 ↔ ((mh &&& 8) != 0) = false := by simp
    dsimp only [Fin.isValue]
    simp only [Nat.not_lt_zero, false_and, ↓reduceIte, Nat.zero_add, Nat.sub_zero,
      show (1 : Nat) <<< 1 = 2 from rfl, show (1 : Nat) <<< 2 = 4 from rfl, show (1 : Nat) <<< 3 = 8 from rfl,
      show (3 : Nat) - 1 = 2 from rfl, show (3 : Nat) - 2 = 1 from rfl, show (3 : Nat) - 3 = 0 from rfl,
      show (2 : Nat) ^ 2 = 4 from rfl, show (2 : Nat) ^ 1 = 2 from rfl, show (2 : Nat) ^ 0 = 1 from rfl,
      one_mul]
    by_cases h2 : (mh &&& 2) = 0 <;> by_cases h4 : (mh &&& 4) = 0 <;> by_cases h8 : (mh &&& 8) = 0 <;>
      simp [h2, h4, h8]
  dsimp only
  unfold evalDs0SideN
  set b0 := (mh &&& 1) != 0
  set b1 := (mh &&& 2) != 0
  set b2 := (mh &&& 4) != 0
  set b3 := (mh &&& 8) != 0
  by_cases hc1 : (v == 0 && b1 && b2 && b3) = true
  · rw [if_pos hc1]
    simp only [Bool.and_eq_true, beq_iff_eq] at hc1
    obtain ⟨⟨⟨hv0, hb1⟩, hb2⟩, hb3⟩ := hc1
    refine ⟨by simp, fun k hk => ?_⟩
    have hsum : ∑ w : RankOf is0, cVSide is0 f40 0 mh (fun _ => 0) w ^ v * dOSide is0 f40 0 mh (fun _ => 0) w ^ k =
        if k = 0 then NOf is0 else 0 := by
      have hterm : ∀ w : RankOf is0, cVSide is0 f40 0 mh (fun _ => 0) w ^ v * dOSide is0 f40 0 mh (fun _ => 0) w ^ k =
          if k = 0 then 1 else 0 := by
        intro w; rw [hv0, hdO_eq w, hb1, hb2, hb3]
        cases k <;> simp
      simp_rw [hterm]
      cases k <;> simp [rankOf_card]
    rw [hsum]
    cases k with
    | zero => rfl
    | succ k' =>
      change PairDPKSplitData.listGetN (List.replicate oMax 0) k' = if k' + 1 = 0 then NOf is0 else 0
      rw [splitListGetN_eq, listGetN_replicate 0 oMax (by omega)]; simp
  · rw [if_neg hc1]
    by_cases hc2 : (b1 && b2 && b3) = true
    · rw [if_pos hc2]
      simp only [Bool.and_eq_true] at hc2
      obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hc2
      refine ⟨by simp, fun k hk => ?_⟩
      let fV (t : Nat × Nat × Nat × Nat) : Nat :=
        getGrid4 (pfOf is0) (if b0 then t.1 else D0Of is0) t.2.1 t.2.2.1 t.2.2.2 ^ v
      have hfold : ∀ (ws : List (Nat × Nat × Nat × Nat × Nat)) (acc : Nat),
          ws.foldl (fun a w =>
            let p0 := if b0 then PairDPKSplitData.listGet [] (pfOf is0) w.1 else PairDPKSplitData.listGet [] (pfOf is0) (D0Of is0)
            let cV := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 w.2.1) w.2.2.1) w.2.2.2.1
            a + w.2.2.2.2 * cV ^ v) acc = acc + (ws.map fun w => w.2.2.2.2 * fV (coords5 w)).sum := by
        intro ws; induction ws with
        | nil => intro acc; simp
        | cons w ws ih =>
          intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
          have hstep : PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet []
              (if b0 then PairDPKSplitData.listGet [] (pfOf is0) w.1 else PairDPKSplitData.listGet [] (pfOf is0) (D0Of is0))
              w.2.1) w.2.2.1) w.2.2.2.1 ^ v = fV (coords5 w) := by
            dsimp only [fV, coords5, getGrid4, getGrid3]; cases b0 <;> simp [splitListGet_eq, splitListGetN_eq]
          rw [hstep]; omega
      have hsum : ∑ w : RankOf is0, cVSide is0 f40 0 mh (fun _ => 0) w ^ v * dOSide is0 f40 0 mh (fun _ => 0) w ^ k =
          if k = 0 then ((cwsOf is0).map fun w => w.2.2.2.2 * fV (coords5 w)).sum else 0 := by
        have hterm : ∀ w : RankOf is0, cVSide is0 f40 0 mh (fun _ => 0) w ^ v * dOSide is0 f40 0 mh (fun _ => 0) w ^ k =
            if k = 0 then fV (cwTupleR w) else 0 := by
          intro w; rw [hcV_eq w, hdO_eq w, hb1, hb2, hb3]
          cases k <;> simp [fV, b0]
        simp_rw [hterm]
        cases k with
        | zero => simp [sum_rank_eq_cws]
        | succ k' => simp
      dsimp only
      rw [hsum, hfold, Nat.zero_add]
      cases k with
      | zero => rfl
      | succ k' =>
        change PairDPKSplitData.listGetN (List.replicate oMax 0) k' = if k' + 1 = 0 then ((cwsOf is0).map fun w => w.2.2.2.2 * fV (coords5 w)).sum else 0
        rw [splitListGetN_eq, listGetN_replicate 0 oMax (by omega)]; simp
    · rw [if_neg hc2]
      let fV (t : Nat × Nat × Nat × Nat) : Nat :=
        getGrid4 (pfOf is0) (if b0 then t.1 else D0Of is0) (if b1 then t.2.1 else D1Of is0)
          (if b2 then t.2.2.1 else D2Of is0) (if b3 then t.2.2.2 else D3Of is0)
      let fO (t : Nat × Nat × Nat × Nat) : Nat :=
        (if b1 then 0 else 4 * getGrid4 (pfOf is0) (if b0 then t.1 else D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0)) +
        (if b2 then 0 else 2 * getGrid4 (pfOf is0) (if b0 then t.1 else D0Of is0) (if b1 then t.2.1 else D1Of is0) (D2Of is0) (D3Of is0)) +
        (if b3 then 0 else getGrid4 (pfOf is0) (if b0 then t.1 else D0Of is0) (if b1 then t.2.1 else D1Of is0) (if b2 then t.2.2.1 else D2Of is0) (D3Of is0))
      have hfold : ∀ (ws : List (Nat × Nat × Nat × Nat × Nat)) (acc : List Nat), acc.length = oMax + 1 →
          let r := ws.foldl (fun a w =>
            let p0 := if b0 then PairDPKSplitData.listGet [] (pfOf is0) w.1 else PairDPKSplitData.listGet [] (pfOf is0) (D0Of is0)
            let p1 := PairDPKSplitData.listGet [] p0 (if b1 then w.2.1 else D1Of is0)
            let p2 := PairDPKSplitData.listGet [] p1 (if b2 then w.2.2.1 else D2Of is0)
            let wt := if v == 0 then w.2.2.2.2 else w.2.2.2.2 * (PairDPKSplitData.listGetN p2 (if b3 then w.2.2.2.1 else D3Of is0)) ^ v
            if wt == 0 then a
            else
              let d1 := if b1 then 0 else 4 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 (D1Of is0)) (D2Of is0)) (D3Of is0)
              let d2 := if b2 then 0 else 2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 (D2Of is0)) (D3Of is0)
              let d3 := if b3 then 0 else PairDPKSplitData.listGetN p2 (D3Of is0)
              addScalePows wt (d1 + d2 + d3) a) acc
          r.length = oMax + 1 ∧
          ∀ k ≤ oMax, PairDPKSplitData.listGetN r k =
            PairDPKSplitData.listGetN acc k + (ws.map fun w => w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k)).sum := by
        intro ws; induction ws with
        | nil => intro acc hacc; exact ⟨hacc, fun k _ => by simp⟩
        | cons w ws ih =>
          intro acc hacc
          have hp0 : (if b0 then PairDPKSplitData.listGet [] (pfOf is0) w.1 else PairDPKSplitData.listGet [] (pfOf is0) (D0Of is0)) =
              PairDPLocalGrids.listGet [] (pfOf is0) (if b0 then w.1 else D0Of is0) := by
            cases b0 <;> simp [splitListGet_eq]
          have hwt : (if v == 0 then w.2.2.2.2 else w.2.2.2.2 * (PairDPKSplitData.listGetN
              (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet []
                (if b0 then PairDPKSplitData.listGet [] (pfOf is0) w.1 else PairDPKSplitData.listGet [] (pfOf is0) (D0Of is0))
                (if b1 then w.2.1 else D1Of is0)) (if b2 then w.2.2.1 else D2Of is0))
              (if b3 then w.2.2.2.1 else D3Of is0)) ^ v) = w.2.2.2.2 * fV (coords5 w) ^ v := by
            cases v with
            | zero => simp
            | succ v' => rw [hp0]; simp only [beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, splitListGet_eq, splitListGetN_eq]; rfl
          have hd : ((if b1 then 0 else 4 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet []
                (if b0 then PairDPKSplitData.listGet [] (pfOf is0) w.1 else PairDPKSplitData.listGet [] (pfOf is0) (D0Of is0)) (D1Of is0)) (D2Of is0)) (D3Of is0)) +
              (if b2 then 0 else 2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
                (PairDPKSplitData.listGet [] (if b0 then PairDPKSplitData.listGet [] (pfOf is0) w.1 else PairDPKSplitData.listGet [] (pfOf is0) (D0Of is0)) (if b1 then w.2.1 else D1Of is0)) (D2Of is0)) (D3Of is0)) +
              (if b3 then 0 else PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
                (PairDPKSplitData.listGet [] (if b0 then PairDPKSplitData.listGet [] (pfOf is0) w.1 else PairDPKSplitData.listGet [] (pfOf is0) (D0Of is0)) (if b1 then w.2.1 else D1Of is0)) (if b2 then w.2.2.1 else D2Of is0)) (D3Of is0))) = fO (coords5 w) := by
            rw [hp0]; simp only [splitListGet_eq, splitListGetN_eq]; rfl
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [hwt]
          by_cases hwz : w.2.2.2.2 * fV (coords5 w) ^ v = 0
          · have hih := ih acc hacc
            refine ⟨by simpa [hwz] using hih.1, fun k hk => ?_⟩
            have h0 : w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k) = 0 := by
              rw [← Nat.mul_assoc, hwz, Nat.zero_mul]
            simpa [hwz, h0, Nat.zero_add] using hih.2 k hk
          · have hbf : (w.2.2.2.2 * fV (coords5 w) ^ v == 0) = false := beq_false_of_ne hwz
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, hd]
            have hih := ih (addScalePows (w.2.2.2.2 * fV (coords5 w) ^ v) (fO (coords5 w)) acc) (by rw [addScalePows_len, hacc])
            refine ⟨hih.1, fun k hk => ?_⟩
            rw [hih.2 k hk, addScalePows_getN _ _ _ (by omega), Nat.mul_assoc]; omega
      have hr := hfold (cwsOf is0) (List.replicate (oMax + 1) 0) List.length_replicate
      refine ⟨hr.1, fun k hk => ?_⟩
      rw [hr.2 k hk, splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega), Nat.zero_add,
        ← sum_rank_eq_cws is0 (fun x => fV x ^ v * fO x ^ k)]
      refine Finset.sum_congr rfl fun w _ => by rw [hcV_eq w, hdO_eq w]

theorem evalDs0Nat_spec (is0 : Bool) (v1 v2 oMax : Nat) (ho : oMax ≤ 6) :
    let res := evalDs0Nat (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) (cwsOf is0) v1 v2 oMax
    res.length = 256 ∧
    ∀ m1h < 16, ∀ m2h < 16,
      (PairDPKSplitData.listGet [] res (m1h * 16 + m2h)).length = oMax + 1 ∧
      ∀ o ≤ oMax,
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] res (m1h * 16 + m2h)) o =
          TMath is0 f40 0 m1h m2h v1 v2 o := by
  dsimp only
  unfold evalDs0Nat
  set z0 := List.replicate (oMax + 1) 0
  set f1 := (List.range 16).map fun mh =>
    if ((mh &&& 1) != 0) && decide (v2 > 0) then z0
    else evalDs0SideN (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) (cwsOf is0) v1 oMax mh
  set f2 := if v1 == v2 then f1 else (List.range 16).map fun mh =>
    if ((mh &&& 1) != 0) && decide (v1 > 0) then z0
    else evalDs0SideN (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) (cwsOf is0) v2 oMax mh
  refine ⟨by simp [List.length_flatMap], fun m1h hm1 m2h hm2 => ?_⟩
  rw [splitListGet_eq, listGet_flatMap_range [] 16 16 _ (fun _ _ => by simp) hm1 hm2,
      listGet_map_range [] 16 _ hm2]
  have hf1 : ¬ (((m1h &&& 1) != 0) = true ∧ v2 > 0) →
      NOf is0 = (Finset.univ.filter fun _ : RankOf is0 => True).card ∧
      (PairDPKSplitData.listGet z0 f1 m1h).length = oMax + 1 ∧
      ∀ k ≤ oMax, PairDPKSplitData.listGetN (PairDPKSplitData.listGet z0 f1 m1h) k =
        ∑ w : RankOf is0, if True then cVSide is0 f40 0 m1h (fun _ => 0) w ^ v1 * dOSide is0 f40 0 m1h (fun _ => 0) w ^ k else 0 := by
    intro hnot
    have hcond : (((m1h &&& 1) != 0) && decide (v2 > 0)) = false := by
      cases hb : ((m1h &&& 1) != 0)
      · rfl
      · simp only [Bool.true_and, decide_eq_false_iff_not]; exact fun hv => hnot ⟨hb, hv⟩
    have hget : PairDPKSplitData.listGet z0 f1 m1h =
        evalDs0SideN (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) (cwsOf is0) v1 oMax m1h := by
      rw [splitListGet_eq, listGet_map_range z0 16 _ hm1, hcond]; rfl
    rw [hget]
    have hsp := evalDs0SideN_spec is0 v1 oMax m1h hm1
    refine ⟨by simp [rankOf_card], hsp.1, fun k hk => by simpa using hsp.2 k hk⟩
  have hf2 : ¬ (((m2h &&& 1) != 0) = true ∧ v1 > 0) →
      NOf is0 = (Finset.univ.filter fun _ : RankOf is0 => True).card ∧
      (PairDPKSplitData.listGet z0 f2 m2h).length = oMax + 1 ∧
      ∀ k ≤ oMax, PairDPKSplitData.listGetN (PairDPKSplitData.listGet z0 f2 m2h) k =
        ∑ w : RankOf is0, if True then cVSide is0 f40 0 m2h (fun _ => 0) w ^ v2 * dOSide is0 f40 0 m2h (fun _ => 0) w ^ k else 0 := by
    intro hnot
    have hget : PairDPKSplitData.listGet z0 f2 m2h =
        evalDs0SideN (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) (cwsOf is0) v2 oMax m2h := by
      dsimp only [f2]
      by_cases heq : v1 = v2
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte]
        have hcond : (((m2h &&& 1) != 0) && decide (v1 > 0)) = false := by
          cases hb : ((m2h &&& 1) != 0)
          · rfl
          · simp only [Bool.true_and, decide_eq_false_iff_not]; exact fun hv => hnot ⟨hb, hv⟩
        rw [splitListGet_eq, listGet_map_range z0 16 _ hm2, hcond]; rfl
      · have hbf : (v1 == v2) = false := beq_false_of_ne heq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hcond : (((m2h &&& 1) != 0) && decide (v1 > 0)) = false := by
          cases hb : ((m2h &&& 1) != 0)
          · rfl
          · simp only [Bool.true_and, decide_eq_false_iff_not]; exact fun hv => hnot ⟨hb, hv⟩
        rw [splitListGet_eq, listGet_map_range z0 16 _ hm2, hcond]; rfl
    rw [hget]
    have hsp := evalDs0SideN_spec is0 v2 oMax m2h hm2
    refine ⟨by simp [rankOf_card], hsp.1, fun k hk => by simpa using hsp.2 k hk⟩
  have hcb := combineSides_spec (fun _ => True) (fun _ => True)
    (cVSide is0 f40 0 m1h (fun _ => 0)) (dOSide is0 f40 0 m1h (fun _ => 0))
    (cVSide is0 f40 0 m2h (fun _ => 0)) (dOSide is0 f40 0 m2h (fun _ => 0))
    ((m1h &&& 1) != 0) ((m2h &&& 1) != 0) v1 v2 oMax ho
    (NOf is0, PairDPKSplitData.listGet z0 f1 m1h) (NOf is0, PairDPKSplitData.listGet z0 f2 m2h)
    hf1 hf2
  refine ⟨hcb.1, fun o ho' => ?_⟩
  rw [hcb.2 o ho']
  unfold TMath
  refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
  have hc0 : c0Shared is0 f40 0 (fun d => max (cwCoordR w1 d) (cwCoordR w2 d)) = 0 := by
    unfold c0Shared; refine Finset.sum_eq_zero fun d _ => by simp
  have h1cV : cVSide is0 f40 0 m1h (fun d => max (cwCoordR w1 d) (cwCoordR w2 d)) w1 =
      cVSide is0 f40 0 m1h (fun _ => 0) w1 := by
    unfold cVSide threshSide; simp
  have h2cV : cVSide is0 f40 0 m2h (fun d => max (cwCoordR w1 d) (cwCoordR w2 d)) w2 =
      cVSide is0 f40 0 m2h (fun _ => 0) w2 := by
    unfold cVSide threshSide; simp
  have h1dO : dOSide is0 f40 0 m1h (fun d => max (cwCoordR w1 d) (cwCoordR w2 d)) w1 =
      dOSide is0 f40 0 m1h (fun _ => 0) w1 := by
    unfold dOSide threshSide; simp
  have h2dO : dOSide is0 f40 0 m2h (fun d => max (cwCoordR w1 d) (cwCoordR w2 d)) w2 =
      dOSide is0 f40 0 m2h (fun _ => 0) w2 := by
    unfold dOSide threshSide; simp
  simp only [and_self, ↓reduceIte, hc0, Nat.zero_add, h1cV, h2cV, h1dO, h2dO]

/-! #### 4c. `evalDs1Nat_spec` -/

noncomputable def cV1Of (is0 : Bool) (e0 mh : Nat) (w : RankOf is0) : Nat :=
  getGrid4 (pfOf is0) e0
    (if (mh &&& 1) != 0 then cwCoordR w f41 else D1Of is0)
    (if (mh &&& 2) != 0 then cwCoordR w f42 else D2Of is0)
    (if (mh &&& 4) != 0 then cwCoordR w f43 else D3Of is0)

noncomputable def dO1Of (is0 : Bool) (e0 mh : Nat) (w : RankOf is0) : Nat :=
  (if (mh &&& 2) != 0 then 0 else
    2 * getGrid4 (pfOf is0) e0 (if (mh &&& 1) != 0 then cwCoordR w f41 else D1Of is0) (D2Of is0) (D3Of is0)) +
  (if (mh &&& 4) != 0 then 0 else
    getGrid4 (pfOf is0) e0 (if (mh &&& 1) != 0 then cwCoordR w f41 else D1Of is0)
      (if (mh &&& 2) != 0 then cwCoordR w f42 else D2Of is0) (D3Of is0))

theorem cVSide_ds1_eq (is0 : Bool) (mu mh : Nat) (hmu : mu < 2) (e : Fin 4 → Nat) (w : RankOf is0) :
    cVSide is0 f41 mu mh e w = cV1Of is0 (if mu = 0 then D0Of is0 else e f40) mh w := by
  unfold cVSide cV1Of threshSide capD
  have h1 : (1 : Nat) <<< (1 - 1) = 1 := rfl
  have h2 : (1 : Nat) <<< (2 - 1) = 2 := rfl
  have h4 : (1 : Nat) <<< (3 - 1) = 4 := rfl
  interval_cases mu <;> simp [h1, h2, h4]

theorem dOSide_ds1_eq (is0 : Bool) (mu mh : Nat) (hmu : mu < 2) (e : Fin 4 → Nat) (w : RankOf is0) :
    dOSide is0 f41 mu mh e w = dO1Of is0 (if mu = 0 then D0Of is0 else e f40) mh w := by
  unfold dOSide dO1Of threshSide capD
  rw [Fin.sum_univ_four]
  have h1 : (1 : Nat) <<< (1 - 1) = 1 := rfl
  have h2 : (1 : Nat) <<< (2 - 1) = 2 := rfl
  have h4 : (1 : Nat) <<< (3 - 1) = 4 := rfl
  dsimp only [Fin.isValue]
  interval_cases mu <;> (
    simp only [show ¬ (1 < 0) by omega, show ¬ (1 < 1) by omega, show (1 : Nat) < 2 by omega,
      show (1 : Nat) < 3 by omega, false_and, true_and, ↓reduceIte, Nat.zero_add,
      show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, show ¬ (2 < 2) by omega, show ¬ (3 < 2) by omega,
      show (0 : Nat) < 3 by omega, show (2 : Nat) < 3 by omega, show ¬ (3 < 3) by omega,
      show (3 : Nat) - 2 = 1 from rfl, show (3 : Nat) - 3 = 0 from rfl,
      show (2 : Nat) ^ 1 = 2 from rfl, show (2 : Nat) ^ 0 = 1 from rfl, one_mul, h1, h2, h4]
    by_cases hb2 : (mh &&& 2) = 0 <;> by_cases hb4 : (mh &&& 4) = 0 <;> simp [hb2, hb4])

theorem c0Shared_ds1_eq (is0 : Bool) (mu : Nat) (hmu : mu < 2) (e : Fin 4 → Nat) :
    c0Shared is0 f41 mu e = if mu = 0 then 8 * NOf is0 else 0 := by
  unfold c0Shared
  rw [Fin.sum_univ_four]
  dsimp only [Fin.isValue]
  interval_cases mu
  · simp [pfOf_full]
  · simp

theorem evalDs1SidePf_spec (is0 : Bool) (v oMax e0 r0 mh : Nat)
    (he0 : e0 ≤ D0Of is0) (hr0 : r0 ≤ D0Of is0)
    (hmh : mh = 0 ∨ mh = 1 ∨ mh = 2 ∨ mh = 4) :
    let res := evalDs1SidePf (pfOf is0) (D1Of is0) (D2Of is0) (D3Of is0) v oMax e0 r0 mh
    res.1 = (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0).card ∧
    res.2.length = oMax + 1 ∧
    ∀ k ≤ oMax, PairDPKSplitData.listGetN res.2 k =
      ∑ w : RankOf is0, if cwCoordR w f40 < r0 then cV1Of is0 e0 mh w ^ v * dO1Of is0 e0 mh w ^ k else 0 := by
  dsimp only
  have hcnt_eq : (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0).card =
      getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (D3Of is0) := by
    rw [← card_filter_box_eq_pfOf is0 hr0 le_rfl le_rfl le_rfl]
    congr 1; ext w; have h := cwCoordR_lt is0 w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.2.1, h.2.2.1, h.2.2.2, and_true]
  have hdims := pfOf_dims is0
  unfold evalDs1SidePf
  by_cases hr0z : r0 = 0
  · subst hr0z
    simp only [beq_self_eq_true, ↓reduceIte, List.length_replicate, true_and]
    refine ⟨by simp, fun k hk => ?_⟩
    rw [splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega)]; simp
  · have hr0f : (r0 == 0) = false := beq_false_of_ne hr0z
    simp only [hr0f, Bool.false_eq_true, ↓reduceIte]
    have hcnt_def : PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
        (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) r0) (D1Of is0)) (D2Of is0)) (D3Of is0) =
        getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (D3Of is0) := by
      simp only [getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
    by_cases hcz : getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (D3Of is0) = 0
    · have hct : (PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
          (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) r0) (D1Of is0)) (D2Of is0)) (D3Of is0) == 0) = true := by
        rw [hcnt_def, hcz]; rfl
      simp only [hct, ↓reduceIte]
      have hemp : (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0) = ∅ :=
        Finset.card_eq_zero.mp (hcnt_eq.trans hcz)
      refine ⟨(hcnt_eq.trans hcz).symm, List.length_replicate, fun k hk => ?_⟩
      rw [splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega)]
      symm; refine Finset.sum_eq_zero fun w _ => ?_
      have hnot : ¬ cwCoordR w f40 < r0 := fun hlt => by
        have hm : w ∈ Finset.univ.filter (fun w : RankOf is0 => cwCoordR w f40 < r0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [hemp] at hm; cases hm
      rw [if_neg hnot]
    · have hcf : (PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
          (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) r0) (D1Of is0)) (D2Of is0)) (D3Of is0) == 0) = false := by
        rw [hcnt_def]; exact beq_false_of_ne hcz
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      rcases hmh with rfl | rfl | rfl | rfl
      · -- mh = 0
        simp only [beq_self_eq_true, ↓reduceIte, hcnt_def, hcnt_eq, true_and]
        set cV := getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0)
        have hcV_def : PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
            (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) (D1Of is0)) (D2Of is0)) (D3Of is0) = cV := by
          simp only [cV, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
        rw [hcV_def]
        have hsum (k : Nat) : (∑ w : RankOf is0, if cwCoordR w f40 < r0 then cV1Of is0 e0 0 w ^ v * dO1Of is0 e0 0 w ^ k else 0) =
            getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (D3Of is0) * cV ^ v * (3 * cV) ^ k := by
          have hconst : ∀ w : RankOf is0, cV1Of is0 e0 0 w ^ v * dO1Of is0 e0 0 w ^ k = cV ^ v * (3 * cV) ^ k := by
            intro w; unfold cV1Of dO1Of; simp only [Nat.zero_and, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, cV]; ring
          simp_rw [hconst, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcnt_eq]; ring
        by_cases hwtz : getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (D3Of is0) * cV ^ v = 0
        · simp only [hwtz, beq_self_eq_true, ↓reduceIte, List.length_replicate, true_and]
          intro k hk; rw [hsum k, hwtz, Nat.zero_mul, splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega)]
        · have hwf : (getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (D3Of is0) * cV ^ v == 0) = false := beq_false_of_ne hwtz
          simp only [hwf, Bool.false_eq_true, ↓reduceIte, scalePows_len, true_and]
          intro k hk; rw [scalePows_getN _ _ _ _ hk, hsum k]
      · -- mh = 1
        simp only [show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hcnt_def, hcnt_eq, true_and]
        set p0 := PairDPLocalGrids.listGet [] (pfOf is0) e0
        set q0 := PairDPLocalGrids.listGet [] (pfOf is0) r0
        have hp0len : p0.length = D1Of is0 + 1 := hdims.2.1 e0 he0
        have hq0len : q0.length = D1Of is0 + 1 := hdims.2.1 r0 hr0
        have hgo : ∀ (rem : Nat) (hrem : rem ≤ D1Of is0) (acc : List Nat), acc.length = oMax + 1 →
            let idx := D1Of is0 - rem
            let r := evalDs1SidePf.goE1 (D2Of is0) (D3Of is0) v (p0.drop idx) (q0.drop (idx + 1))
              (getGrid4 (pfOf is0) r0 idx (D2Of is0) (D3Of is0)) acc
            r.length = oMax + 1 ∧
            ∀ k ≤ oMax, PairDPKSplitData.listGetN r k =
              PairDPKSplitData.listGetN acc k +
              ∑ j ∈ Finset.range rem,
                (getGrid4 (pfOf is0) r0 (idx + j + 1) (D2Of is0) (D3Of is0) -
                 getGrid4 (pfOf is0) r0 (idx + j) (D2Of is0) (D3Of is0)) *
                (getGrid4 (pfOf is0) e0 (idx + j) (D2Of is0) (D3Of is0)) ^ v *
                (3 * getGrid4 (pfOf is0) e0 (idx + j) (D2Of is0) (D3Of is0)) ^ k := by
          intro rem; induction rem with
          | zero =>
            intro _ acc hacc
            have hqnil : q0.drop (D1Of is0 + 1) = [] := List.drop_eq_nil_of_le (by omega)
            dsimp only
            simp only [Nat.sub_zero, hqnil, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
            unfold evalDs1SidePf.goE1; cases p0.drop (D1Of is0) <;> exact ⟨hacc, fun _ _ => rfl⟩
          | succ rem ih =>
            intro hrem acc hacc
            dsimp only
            set idx := D1Of is0 - (rem + 1)
            have hidx_lt : idx < D1Of is0 := by omega
            have hidx1 : idx + 1 = D1Of is0 - rem := by omega
            rw [drop_eq_cons_get [] p0 (k := idx) (by omega),
                drop_eq_cons_get [] q0 (k := idx + 1) (by omega)]
            unfold evalDs1SidePf.goE1
            dsimp only
            set curQ := getGrid4 (pfOf is0) r0 (idx + 1) (D2Of is0) (D3Of is0)
            set prevQ := getGrid4 (pfOf is0) r0 idx (D2Of is0) (D3Of is0)
            set cV := getGrid4 (pfOf is0) e0 idx (D2Of is0) (D3Of is0)
            have hcurQ : PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
                (PairDPLocalGrids.listGet [] q0 (idx + 1)) (D2Of is0)) (D3Of is0) = curQ := by
              simp [curQ, q0, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
            have hcV : PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
                (PairDPLocalGrids.listGet [] p0 idx) (D2Of is0)) (D3Of is0) = cV := by
              simp [cV, p0, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
            rw [hcurQ, hcV]
            set wt := curQ - prevQ
            set acc' := if wt == 0 then acc else if wt * cV ^ v == 0 then acc else addScalePows (wt * cV ^ v) (3 * cV) acc
            have hacc'L : acc'.length = oMax + 1 := by
              dsimp only [acc']; split_ifs <;> simp [addScalePows_len, hacc]
            have hacc'K : ∀ k ≤ oMax, PairDPKSplitData.listGetN acc' k =
                PairDPKSplitData.listGetN acc k + wt * cV ^ v * (3 * cV) ^ k := by
              intro k hk; dsimp only [acc']
              by_cases h1 : wt = 0
              · simp [h1]
              · have h1f : (wt == 0) = false := beq_false_of_ne h1
                simp only [h1f, Bool.false_eq_true, ↓reduceIte]
                by_cases h2 : wt * cV ^ v = 0
                · simp [h2]
                · have h2f : (wt * cV ^ v == 0) = false := beq_false_of_ne h2
                  simp only [h2f, Bool.false_eq_true, ↓reduceIte]
                  exact addScalePows_getN _ _ _ (by omega)
            have hih := ih (by omega) acc' hacc'L
            rw [← hidx1] at hih
            refine ⟨hih.1, fun k hk => ?_⟩
            rw [hih.2 k hk, hacc'K k hk, Finset.sum_range_succ']
            have hstep : ∑ j ∈ Finset.range rem,
                (getGrid4 (pfOf is0) r0 (idx + (j + 1) + 1) (D2Of is0) (D3Of is0) -
                 getGrid4 (pfOf is0) r0 (idx + (j + 1)) (D2Of is0) (D3Of is0)) *
                getGrid4 (pfOf is0) e0 (idx + (j + 1)) (D2Of is0) (D3Of is0) ^ v *
                (3 * getGrid4 (pfOf is0) e0 (idx + (j + 1)) (D2Of is0) (D3Of is0)) ^ k =
                ∑ j ∈ Finset.range rem,
                (getGrid4 (pfOf is0) r0 (idx + 1 + j + 1) (D2Of is0) (D3Of is0) -
                 getGrid4 (pfOf is0) r0 (idx + 1 + j) (D2Of is0) (D3Of is0)) *
                getGrid4 (pfOf is0) e0 (idx + 1 + j) (D2Of is0) (D3Of is0) ^ v *
                (3 * getGrid4 (pfOf is0) e0 (idx + 1 + j) (D2Of is0) (D3Of is0)) ^ k :=
              Finset.sum_congr rfl fun j _ => by simp only [show idx + (j + 1) = idx + 1 + j by omega]
            rw [hstep]; dsimp only [wt, curQ, prevQ, cV]; simp only [Nat.add_zero]; omega
        have h0 := hgo (D1Of is0) le_rfl (List.replicate (oMax + 1) 0) List.length_replicate
        simp only [Nat.sub_self, List.drop_zero, pfOf_zero1 is0 r0 (D2Of is0) (D3Of is0) hr0 le_rfl le_rfl] at h0
        have htail : q0.drop 1 = q0.tail := by cases q0 <;> rfl
        rw [htail] at h0
        simp only [splitListGet_eq]
        refine ⟨h0.1, fun k hk => ?_⟩
        rw [h0.2 k hk, splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega), Nat.zero_add]
        -- Fiber over `cwCoordR w f41 = e1 < D1Of is0`
        have hpart : (∑ w : RankOf is0, if cwCoordR w f40 < r0 then cV1Of is0 e0 1 w ^ v * dO1Of is0 e0 1 w ^ k else 0) =
            ∑ e1 ∈ Finset.range (D1Of is0),
              (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 = e1).card *
              getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0) ^ v *
              (3 * getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0)) ^ k := by
          have h1 : ∀ e1 ∈ Finset.range (D1Of is0),
              (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 = e1).card *
              getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0) ^ v *
              (3 * getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0)) ^ k =
              ∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 = e1 then
                cV1Of is0 e0 1 w ^ v * dO1Of is0 e0 1 w ^ k else 0 := by
            intro e1 _
            rw [← Finset.sum_filter]
            have hcon : ∀ w ∈ Finset.univ.filter (fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 = e1),
                cV1Of is0 e0 1 w ^ v * dO1Of is0 e0 1 w ^ k =
                getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0) ^ v * (3 * getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0)) ^ k := by
              intro w hw; have he1 := (Finset.mem_filter.mp hw).2.2
              unfold cV1Of dO1Of
              simp only [show (1 &&& 1 != 0) = true from rfl, show (1 &&& 2 != 0) = false from rfl,
                show (1 &&& 4 != 0) = false from rfl, ↓reduceIte, Bool.false_eq_true, he1]; ring
            rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hlt : cwCoordR w f40 < r0
          · rw [if_pos hlt, Finset.sum_eq_single (cwCoordR w f41)]
            · rw [if_pos ⟨hlt, rfl⟩]
            · intro b _ hne; exact if_neg (fun h => hne h.2.symm)
            · intro hmem; exact absurd (Finset.mem_range.mpr (cwCoordR_lt is0 w).2.1) hmem
          · rw [if_neg hlt, Finset.sum_eq_zero]
            intro b _; exact if_neg (fun h => hlt h.1)
        rw [hpart]
        refine Finset.sum_congr rfl fun e1 he1 => ?_
        rw [card_slice_e1 is0 hr0 (Finset.mem_range.mp he1)]; simp only [Nat.zero_add]
      · -- mh = 2
        simp only [show ((2 : Nat) == 0) = false from rfl, show ((2 : Nat) == 1) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hcnt_def, hcnt_eq, true_and]
        set p1 := PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) e0) (D1Of is0)
        set q1 := PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) r0) (D1Of is0)
        have hp1len : p1.length = D2Of is0 + 1 := hdims.2.2.1 e0 he0 (D1Of is0) le_rfl
        have hq1len : q1.length = D2Of is0 + 1 := hdims.2.2.1 r0 hr0 (D1Of is0) le_rfl
        have hgo : ∀ (rem : Nat) (hrem : rem ≤ D2Of is0) (acc : List Nat), acc.length = oMax + 1 →
            let idx := D2Of is0 - rem
            let r := evalDs1SidePf.goE2 (D3Of is0) v (p1.drop idx) (q1.drop (idx + 1))
              (getGrid4 (pfOf is0) r0 (D1Of is0) idx (D3Of is0)) acc
            r.length = oMax + 1 ∧
            ∀ k ≤ oMax, PairDPKSplitData.listGetN r k =
              PairDPKSplitData.listGetN acc k +
              ∑ j ∈ Finset.range rem,
                (getGrid4 (pfOf is0) r0 (D1Of is0) (idx + j + 1) (D3Of is0) -
                 getGrid4 (pfOf is0) r0 (D1Of is0) (idx + j) (D3Of is0)) *
                (getGrid4 (pfOf is0) e0 (D1Of is0) (idx + j) (D3Of is0)) ^ v *
                (getGrid4 (pfOf is0) e0 (D1Of is0) (idx + j) (D3Of is0)) ^ k := by
          intro rem; induction rem with
          | zero =>
            intro _ acc hacc
            have hqnil : q1.drop (D2Of is0 + 1) = [] := List.drop_eq_nil_of_le (by omega)
            dsimp only
            simp only [Nat.sub_zero, hqnil, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
            unfold evalDs1SidePf.goE2; cases p1.drop (D2Of is0) <;> exact ⟨hacc, fun _ _ => rfl⟩
          | succ rem ih =>
            intro hrem acc hacc
            dsimp only
            set idx := D2Of is0 - (rem + 1)
            have hidx_lt : idx < D2Of is0 := by omega
            have hidx1 : idx + 1 = D2Of is0 - rem := by omega
            rw [drop_eq_cons_get [] p1 (k := idx) (by omega),
                drop_eq_cons_get [] q1 (k := idx + 1) (by omega)]
            unfold evalDs1SidePf.goE2
            dsimp only
            set curQ := getGrid4 (pfOf is0) r0 (D1Of is0) (idx + 1) (D3Of is0)
            set prevQ := getGrid4 (pfOf is0) r0 (D1Of is0) idx (D3Of is0)
            set cV := getGrid4 (pfOf is0) e0 (D1Of is0) idx (D3Of is0)
            have hcurQ : PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] q1 (idx + 1)) (D3Of is0) = curQ := by
              simp [curQ, q1, getGrid4, getGrid3, splitListGetN_eq]
            have hcV : PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] p1 idx) (D3Of is0) = cV := by
              simp [cV, p1, getGrid4, getGrid3, splitListGetN_eq]
            rw [hcurQ, hcV]
            set wt := curQ - prevQ
            set acc' := if wt == 0 then acc else if wt * cV ^ v == 0 then acc else addScalePows (wt * cV ^ v) cV acc
            have hacc'L : acc'.length = oMax + 1 := by
              dsimp only [acc']; split_ifs <;> simp [addScalePows_len, hacc]
            have hacc'K : ∀ k ≤ oMax, PairDPKSplitData.listGetN acc' k =
                PairDPKSplitData.listGetN acc k + wt * cV ^ v * cV ^ k := by
              intro k hk; dsimp only [acc']
              by_cases h1 : wt = 0
              · simp [h1]
              · have h1f : (wt == 0) = false := beq_false_of_ne h1
                simp only [h1f, Bool.false_eq_true, ↓reduceIte]
                by_cases h2 : wt * cV ^ v = 0
                · simp [h2]
                · have h2f : (wt * cV ^ v == 0) = false := beq_false_of_ne h2
                  simp only [h2f, Bool.false_eq_true, ↓reduceIte]
                  exact addScalePows_getN _ _ _ (by omega)
            have hih := ih (by omega) acc' hacc'L
            rw [← hidx1] at hih
            refine ⟨hih.1, fun k hk => ?_⟩
            rw [hih.2 k hk, hacc'K k hk, Finset.sum_range_succ']
            have hstep : ∑ j ∈ Finset.range rem,
                (getGrid4 (pfOf is0) r0 (D1Of is0) (idx + (j + 1) + 1) (D3Of is0) -
                 getGrid4 (pfOf is0) r0 (D1Of is0) (idx + (j + 1)) (D3Of is0)) *
                getGrid4 (pfOf is0) e0 (D1Of is0) (idx + (j + 1)) (D3Of is0) ^ v *
                getGrid4 (pfOf is0) e0 (D1Of is0) (idx + (j + 1)) (D3Of is0) ^ k =
                ∑ j ∈ Finset.range rem,
                (getGrid4 (pfOf is0) r0 (D1Of is0) (idx + 1 + j + 1) (D3Of is0) -
                 getGrid4 (pfOf is0) r0 (D1Of is0) (idx + 1 + j) (D3Of is0)) *
                getGrid4 (pfOf is0) e0 (D1Of is0) (idx + 1 + j) (D3Of is0) ^ v *
                getGrid4 (pfOf is0) e0 (D1Of is0) (idx + 1 + j) (D3Of is0) ^ k :=
              Finset.sum_congr rfl fun j _ => by simp only [show idx + (j + 1) = idx + 1 + j by omega]
            rw [hstep]; dsimp only [wt, curQ, prevQ, cV]; simp only [Nat.add_zero]; omega
        have h0 := hgo (D2Of is0) le_rfl (List.replicate (oMax + 1) 0) List.length_replicate
        simp only [Nat.sub_self, List.drop_zero, pfOf_zero2 is0 r0 (D1Of is0) (D3Of is0) hr0 le_rfl le_rfl] at h0
        have htail : q1.drop 1 = q1.tail := by cases q1 <;> rfl
        rw [htail] at h0
        simp only [splitListGet_eq]
        refine ⟨h0.1, fun k hk => ?_⟩
        rw [h0.2 k hk, splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega), Nat.zero_add]
        have hpart : (∑ w : RankOf is0, if cwCoordR w f40 < r0 then cV1Of is0 e0 2 w ^ v * dO1Of is0 e0 2 w ^ k else 0) =
            ∑ e2 ∈ Finset.range (D2Of is0),
              (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < D1Of is0 ∧ cwCoordR w f42 = e2).card *
              getGrid4 (pfOf is0) e0 (D1Of is0) e2 (D3Of is0) ^ v *
              getGrid4 (pfOf is0) e0 (D1Of is0) e2 (D3Of is0) ^ k := by
          have h1 : ∀ e2 ∈ Finset.range (D2Of is0),
              (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < D1Of is0 ∧ cwCoordR w f42 = e2).card *
              getGrid4 (pfOf is0) e0 (D1Of is0) e2 (D3Of is0) ^ v *
              getGrid4 (pfOf is0) e0 (D1Of is0) e2 (D3Of is0) ^ k =
              ∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < D1Of is0 ∧ cwCoordR w f42 = e2 then
                cV1Of is0 e0 2 w ^ v * dO1Of is0 e0 2 w ^ k else 0 := by
            intro e2 _
            rw [← Finset.sum_filter]
            have hcon : ∀ w ∈ Finset.univ.filter (fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < D1Of is0 ∧ cwCoordR w f42 = e2),
                cV1Of is0 e0 2 w ^ v * dO1Of is0 e0 2 w ^ k =
                getGrid4 (pfOf is0) e0 (D1Of is0) e2 (D3Of is0) ^ v * getGrid4 (pfOf is0) e0 (D1Of is0) e2 (D3Of is0) ^ k := by
              intro w hw; have he2 := (Finset.mem_filter.mp hw).2.2.2
              unfold cV1Of dO1Of; simp [he2]
            rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hw1 := (cwCoordR_lt is0 w).2.1
          by_cases hlt : cwCoordR w f40 < r0
          · rw [if_pos hlt, Finset.sum_eq_single (cwCoordR w f42)]
            · rw [if_pos ⟨hlt, hw1, rfl⟩]
            · intro b _ hne; exact if_neg (fun h => hne h.2.2.symm)
            · intro hmem; exact absurd (Finset.mem_range.mpr (cwCoordR_lt is0 w).2.2.1) hmem
          · rw [if_neg hlt, Finset.sum_eq_zero]
            intro b _; exact if_neg (fun h => hlt h.1)
        rw [hpart]
        refine Finset.sum_congr rfl fun e2 he2 => ?_
        rw [card_slice_e2 is0 hr0 le_rfl (Finset.mem_range.mp he2)]; simp only [Nat.zero_add]
      · -- mh = 4
        simp only [show ((4 : Nat) == 0) = false from rfl, show ((4 : Nat) == 1) = false from rfl,
          show ((4 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, hcnt_def, hcnt_eq, true_and]
        set p2 := PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) e0) (D1Of is0)) (D2Of is0)
        set q2 := PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) r0) (D1Of is0)) (D2Of is0)
        have hp2len : p2.length = D3Of is0 + 1 := hdims.2.2.2 e0 he0 (D1Of is0) le_rfl (D2Of is0) le_rfl
        have hq2len : q2.length = D3Of is0 + 1 := hdims.2.2.2 r0 hr0 (D1Of is0) le_rfl (D2Of is0) le_rfl
        have hgo : ∀ (rem : Nat) (hrem : rem ≤ D3Of is0) (acc : Nat),
            let idx := D3Of is0 - rem
            evalDs1SidePf.goE3 v (p2.drop idx) (q2.drop (idx + 1))
              (getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) idx) acc =
            acc + ∑ j ∈ Finset.range rem,
              (getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (idx + j + 1) -
               getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (idx + j)) *
              getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (idx + j) ^ v := by
          intro rem; induction rem with
          | zero =>
            intro _ acc
            have hqnil : q2.drop (D3Of is0 + 1) = [] := List.drop_eq_nil_of_le (by omega)
            dsimp only
            simp only [Nat.sub_zero, hqnil, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
            unfold evalDs1SidePf.goE3; cases p2.drop (D3Of is0) <;> rfl
          | succ rem ih =>
            intro hrem acc
            dsimp only
            set idx := D3Of is0 - (rem + 1)
            have hidx_lt : idx < D3Of is0 := by omega
            have hidx1 : idx + 1 = D3Of is0 - rem := by omega
            rw [drop_eq_cons_get 0 p2 (k := idx) (by omega),
                drop_eq_cons_get 0 q2 (k := idx + 1) (by omega)]
            unfold evalDs1SidePf.goE3
            dsimp only
            have hcurQ : PairDPLocalGrids.listGet 0 q2 (idx + 1) = getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (idx + 1) := by
              rw [← listGetN_eq_listGet]; rfl
            have hcV : PairDPLocalGrids.listGet 0 p2 idx = getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) idx := by
              rw [← listGetN_eq_listGet]; rfl
            rw [hcurQ, hcV]
            set wt := getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (idx + 1) - getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) idx
            have hacc' : (if wt == 0 then acc else acc + wt * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) idx ^ v) =
                acc + wt * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) idx ^ v := by
              by_cases hw : wt = 0 <;> simp [hw]
            rw [hacc']
            have hih := ih (by omega) (acc + wt * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) idx ^ v)
            rw [← hidx1] at hih
            rw [hih, Finset.sum_range_succ']
            have hstep : ∑ j ∈ Finset.range rem,
                (getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (idx + (j + 1) + 1) -
                 getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (idx + (j + 1))) *
                getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (idx + (j + 1)) ^ v =
                ∑ j ∈ Finset.range rem,
                (getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (idx + 1 + j + 1) -
                 getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (idx + 1 + j)) *
                getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (idx + 1 + j) ^ v :=
              Finset.sum_congr rfl fun j _ => by simp only [show idx + (j + 1) = idx + 1 + j by omega]
            rw [hstep]; dsimp only [wt]; simp only [Nat.add_zero]; omega
        have hsumV_eq : (if v == 0 then getGrid4 (pfOf is0) r0 (D1Of is0) (D2Of is0) (D3Of is0)
            else evalDs1SidePf.goE3 v p2 q2.tail 0 0) =
            ∑ w : RankOf is0, if cwCoordR w f40 < r0 then cV1Of is0 e0 4 w ^ v else 0 := by
          by_cases hv0 : v = 0
          · subst hv0; simp only [beq_self_eq_true, ↓reduceIte, pow_zero]; rw [← Finset.card_filter, hcnt_eq]
          · have hvf : (v == 0) = false := beq_false_of_ne hv0
            simp only [hvf, Bool.false_eq_true, ↓reduceIte]
            have h0 := hgo (D3Of is0) le_rfl 0
            simp only [Nat.sub_self, List.drop_zero, pfOf_zero3 is0 r0 (D1Of is0) (D2Of is0) hr0 le_rfl le_rfl, Nat.zero_add] at h0
            have htail : q2.drop 1 = q2.tail := by cases q2 <;> rfl
            rw [htail] at h0; rw [h0]
            have hpart : (∑ w : RankOf is0, if cwCoordR w f40 < r0 then cV1Of is0 e0 4 w ^ v else 0) =
                ∑ e3 ∈ Finset.range (D3Of is0),
                  (Finset.univ.filter fun w : RankOf is0 =>
                    cwCoordR w f40 < r0 ∧ cwCoordR w f41 < D1Of is0 ∧ cwCoordR w f42 < D2Of is0 ∧ cwCoordR w f43 = e3).card *
                  getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) e3 ^ v := by
              have h1 : ∀ e3 ∈ Finset.range (D3Of is0),
                  (Finset.univ.filter fun w : RankOf is0 =>
                    cwCoordR w f40 < r0 ∧ cwCoordR w f41 < D1Of is0 ∧ cwCoordR w f42 < D2Of is0 ∧ cwCoordR w f43 = e3).card *
                  getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) e3 ^ v =
                  ∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < D1Of is0 ∧ cwCoordR w f42 < D2Of is0 ∧ cwCoordR w f43 = e3 then
                    cV1Of is0 e0 4 w ^ v else 0 := by
                intro e3 _; rw [← Finset.sum_filter]
                have hcon : ∀ w ∈ Finset.univ.filter (fun w : RankOf is0 =>
                    cwCoordR w f40 < r0 ∧ cwCoordR w f41 < D1Of is0 ∧ cwCoordR w f42 < D2Of is0 ∧ cwCoordR w f43 = e3),
                    cV1Of is0 e0 4 w ^ v = getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) e3 ^ v := by
                  intro w hw; have he3 := (Finset.mem_filter.mp hw).2.2.2.2; unfold cV1Of; simp [he3]
                rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              have hw := cwCoordR_lt is0 w
              by_cases hlt : cwCoordR w f40 < r0
              · rw [if_pos hlt, Finset.sum_eq_single (cwCoordR w f43)]
                · rw [if_pos ⟨hlt, hw.2.1, hw.2.2.1, rfl⟩]
                · intro b _ hne; exact if_neg (fun h => hne h.2.2.2.symm)
                · intro hmem; exact absurd (Finset.mem_range.mpr hw.2.2.2) hmem
              · rw [if_neg hlt, Finset.sum_eq_zero]; intro b _; exact if_neg (fun h => hlt h.1)
            rw [hpart]
            refine Finset.sum_congr rfl fun e3 he3 => ?_
            rw [card_slice_e3 is0 hr0 le_rfl le_rfl (Finset.mem_range.mp he3)]
        simp only [splitListGet_eq, splitListGetN_eq]
        rw [show PairDPLocalGrids.listGetN p2 (D3Of is0) = getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0) from rfl]
        rw [hsumV_eq]
        set S := ∑ w : RankOf is0, if cwCoordR w f40 < r0 then cV1Of is0 e0 4 w ^ v else 0
        set d2 := 2 * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0)
        have hsumK (k : Nat) : (∑ w : RankOf is0, if cwCoordR w f40 < r0 then cV1Of is0 e0 4 w ^ v * dO1Of is0 e0 4 w ^ k else 0) =
            S * d2 ^ k := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs with hlt
          · unfold dO1Of; simp [d2]
          · simp
        by_cases hSz : S = 0
        · simp only [hSz, beq_self_eq_true, ↓reduceIte, List.length_replicate, true_and]
          intro k hk; rw [hsumK k, hSz, Nat.zero_mul, listGetN_replicate 0 (oMax + 1) (by omega)]
        · have hSf : (S == 0) = false := beq_false_of_ne hSz
          simp only [hSf, Bool.false_eq_true, ↓reduceIte, scalePows_len, true_and]
          intro k hk; rw [← splitListGetN_eq, scalePows_getN _ _ _ _ hk, hsumK k]

theorem evalDs1ForE0Fast_spec (is0 : Bool) (v oMax e0 mh : Nat)
    (he0 : e0 ≤ D0Of is0) (hmh : mh < 8) :
    let rHi := if e0 = D0Of is0 then D0Of is0 else e0 + 1
    let rLo := if e0 = D0Of is0 then 0 else e0
    let res := evalDs1ForE0Fast (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (cwsByE0Of is0) v oMax e0 mh
    (res.1.1 = (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < rHi).card ∧
     res.1.2.length = oMax + 1 ∧
     ∀ k ≤ oMax, PairDPKSplitData.listGetN res.1.2 k =
       ∑ w : RankOf is0, if cwCoordR w f40 < rHi then cV1Of is0 e0 mh w ^ v * dO1Of is0 e0 mh w ^ k else 0) ∧
    (res.2.1 = (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < rLo).card ∧
     res.2.2.length = oMax + 1 ∧
     ∀ k ≤ oMax, PairDPKSplitData.listGetN res.2.2 k =
       ∑ w : RankOf is0, if cwCoordR w f40 < rLo then cV1Of is0 e0 mh w ^ v * dO1Of is0 e0 mh w ^ k else 0) := by
  dsimp only
  set rHi := if e0 = D0Of is0 then D0Of is0 else e0 + 1
  set rLo := if e0 = D0Of is0 then 0 else e0
  have hrHi : rHi ≤ D0Of is0 := by dsimp only [rHi]; split_ifs <;> omega
  have hrLo : rLo ≤ D0Of is0 := by dsimp only [rLo]; split_ifs <;> omega
  unfold evalDs1ForE0Fast
  by_cases hpf : mh = 0 ∨ mh = 1 ∨ mh = 2 ∨ mh = 4
  · have hpfB : (mh == 0 || mh == 1 || mh == 2 || mh == 4) = true := by
      rcases hpf with rfl | rfl | rfl | rfl <;> rfl
    rw [if_pos hpfB]
    have hhi_eq : (if (e0 == D0Of is0) = true then D0Of is0 else e0 + 1) = rHi := by simp [rHi]
    have hlo_eq : (if (e0 == D0Of is0) = true then 0 else e0) = rLo := by simp [rLo]
    rw [hhi_eq, hlo_eq]
    exact ⟨evalDs1SidePf_spec is0 v oMax e0 rHi mh he0 hrHi hpf,
           evalDs1SidePf_spec is0 v oMax e0 rLo mh he0 hrLo hpf⟩
  · have hpfB : (mh == 0 || mh == 1 || mh == 2 || mh == 4) = false := by
      have : mh = 3 ∨ mh = 5 ∨ mh = 6 ∨ mh = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    rw [if_neg (by simp [hpfB])]
    have hcases : mh = 3 ∨ mh = 5 ∨ mh = 6 ∨ mh = 7 := by omega
    have hcnt_box : ∀ r ≤ D0Of is0,
        (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r).card =
        getGrid4 (pfOf is0) r (D1Of is0) (D2Of is0) (D3Of is0) := by
      intro r hr; rw [← card_filter_box_eq_pfOf is0 hr le_rfl le_rfl le_rfl]
      congr 1; ext w; have h := cwCoordR_lt is0 w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.2.1, h.2.2.1, h.2.2.2, and_true]
    set b1 := (mh &&& 1) != 0
    set b2 := (mh &&& 2) != 0
    set b3 := (mh &&& 4) != 0
    by_cases h23 : (b2 && b3) = true
    · have hm67 : mh = 6 ∨ mh = 7 := by
        rcases hcases with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | simp [b2, b3] at h23
      have hdO0 : ∀ w : RankOf is0, dO1Of is0 e0 mh w = 0 := by
        intro w; rcases hm67 with rfl | rfl <;> simp [dO1Of]
      by_cases hv0 : v = 0
      · subst hv0
        have hcond : ((0 == 0) && b2 && b3) = true := by simpa using h23
        rw [if_pos hcond]
        have hcHi : PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet []
            (PairDPKSplitData.listGet [] (pfOf is0) (if (e0 == D0Of is0) = true then D0Of is0 else e0 + 1)) (D1Of is0)) (D2Of is0)) (D3Of is0) =
            (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < rHi).card := by
          rw [hcnt_box rHi hrHi]; simp [rHi, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
        have hcLo : (if ((e0 == D0Of is0) || (e0 == 0)) = true then 0 else
            PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet []
              (PairDPKSplitData.listGet [] (pfOf is0) e0) (D1Of is0)) (D2Of is0)) (D3Of is0)) =
            (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < rLo).card := by
          rw [hcnt_box rLo hrLo]; dsimp only [rLo]
          by_cases h1 : e0 = D0Of is0
          · simp [h1, pfOf_zero0 is0 (D1Of is0) (D2Of is0) (D3Of is0) le_rfl le_rfl le_rfl]
          · by_cases h2 : e0 = 0
            · simp [h1, h2, pfOf_zero0 is0 (D1Of is0) (D2Of is0) (D3Of is0) le_rfl le_rfl le_rfl]
            · simp [h1, h2, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
        have hsum_rep (r : Nat) (k : Nat) (hk : k ≤ oMax) :
            PairDPKSplitData.listGetN ((Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r).card :: List.replicate oMax 0) k =
            ∑ w : RankOf is0, if cwCoordR w f40 < r then cV1Of is0 e0 mh w ^ 0 * dO1Of is0 e0 mh w ^ k else 0 := by
          simp_rw [pow_zero, one_mul, hdO0]
          cases k with
          | zero => simp only [PairDPKSplitData.listGetN, pow_zero, mul_one]; rw [Finset.card_filter]
          | succ k' =>
            change PairDPKSplitData.listGetN (List.replicate oMax 0) k' = _
            rw [splitListGetN_eq, listGetN_replicate 0 oMax (by omega)]
            simp [zero_pow (Nat.succ_ne_zero k')]
        rw [hcHi, hcLo]
        exact ⟨⟨rfl, by simp, fun k hk => hsum_rep rHi k hk⟩, ⟨rfl, by simp, fun k hk => hsum_rep rLo k hk⟩⟩
      · have hcond : ((v == 0) && b2 && b3) = false := by simp [beq_false_of_ne hv0]
        rw [if_neg (by simp [hcond]), if_pos h23]
        -- `stepB` folds `c + w.wt` and `a + w.wt * cV^v` over buckets
        let fV (t : Nat × Nat × Nat × Nat) : Nat :=
          getGrid4 (pfOf is0) e0 (if b1 then t.2.1 else D1Of is0) t.2.2.1 t.2.2.2 ^ v
        have hstepB : ∀ (ws : List (Nat × Nat × Nat × Nat × Nat)) (cnt s : Nat),
            ws.foldl (fun ⟨c, a⟩ w =>
              let p1 := if b1 then PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1
                        else PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) (D1Of is0)
              let cV := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 w.2.2.1) w.2.2.2.1
              (c + w.2.2.2.2, a + w.2.2.2.2 * cV ^ v)) (cnt, s) =
              (cnt + (ws.map fun w => w.2.2.2.2).sum, s + (ws.map fun w => w.2.2.2.2 * fV (coords5 w)).sum) := by
          intro ws; induction ws with
          | nil => intro cnt s; simp
          | cons w ws ih =>
            intro cnt s; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
            have h1 : PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
                (if b1 then PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1
                 else PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) (D1Of is0))
                w.2.2.1) w.2.2.2.1 ^ v = fV (coords5 w) := by
              dsimp only [fV, coords5, getGrid4, getGrid3]; cases b1 <;> simp [splitListGet_eq, splitListGetN_eq]
            rw [h1]; ext <;> omega
        have hbucket (w0 : Nat) :
            (((cwsOf is0).filter (fun w => w.1 == w0)).map fun w => w.2.2.2.2).sum =
              (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 = w0).card ∧
            (((cwsOf is0).filter (fun w => w.1 == w0)).map fun w => w.2.2.2.2 * fV (coords5 w)).sum =
              ∑ w : RankOf is0, if cwCoordR w f40 = w0 then cV1Of is0 e0 mh w ^ v else 0 := by
          refine ⟨?_, ?_⟩
          · have h1 := sum_rank_filter_e0_eq is0 w0 (fun _ => 1)
            rw [Finset.card_filter]; simpa using h1.symm
          · rw [← sum_rank_filter_e0_eq is0 w0 fV]
            refine Finset.sum_congr rfl fun w _ => ?_
            split_ifs with h
            · rcases hm67 with rfl | rfl <;> simp [fV, cV1Of, b1]
            · rfl
        have hbox_sum (r : Nat) :
            (∑ w0 ∈ Finset.range r, (((cwsOf is0).filter (fun w => w.1 == w0)).map fun w => w.2.2.2.2).sum) =
              (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r).card ∧
            (∑ w0 ∈ Finset.range r, (((cwsOf is0).filter (fun w => w.1 == w0)).map fun w => w.2.2.2.2 * fV (coords5 w)).sum) =
              ∑ w : RankOf is0, if cwCoordR w f40 < r then cV1Of is0 e0 mh w ^ v else 0 := by
          refine ⟨?_, ?_⟩
          · simp_rw [fun w0 => (hbucket w0).1, Finset.card_filter, ← sum_rank_lt_e0_eq]
          · simp_rw [fun w0 => (hbucket w0).2, ← sum_rank_lt_e0_eq]
        have hsum_rep (r : Nat) (k : Nat) (hk : k ≤ oMax) :
            PairDPKSplitData.listGetN ((∑ w : RankOf is0, if cwCoordR w f40 < r then cV1Of is0 e0 mh w ^ v else 0) :: List.replicate oMax 0) k =
            ∑ w : RankOf is0, if cwCoordR w f40 < r then cV1Of is0 e0 mh w ^ v * dO1Of is0 e0 mh w ^ k else 0 := by
          simp_rw [hdO0]
          cases k with
          | zero => simp only [PairDPKSplitData.listGetN, pow_zero, mul_one]
          | succ k' =>
            change PairDPKSplitData.listGetN (List.replicate oMax 0) k' = _
            rw [splitListGetN_eq, listGetN_replicate 0 oMax (by omega)]
            simp [zero_pow (Nat.succ_ne_zero k')]
        by_cases heD0 : e0 = D0Of is0
        · rw [if_pos (beq_iff_eq.mpr heD0)]
          have hfold_all : ∀ (n : Nat) (acc : Nat × Nat),
              ((List.range n).map fun w0 => (cwsOf is0).filter fun w => w.1 == w0).foldl
                (fun p ws => ws.foldl (fun q w =>
                  let p1 := if b1 then PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1
                            else PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) (D1Of is0)
                  let cV := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 w.2.2.1) w.2.2.2.1
                  (q.1 + w.2.2.2.2, q.2 + w.2.2.2.2 * cV ^ v)) p) acc =
              (acc.1 + ∑ w0 ∈ Finset.range n, (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2).sum,
               acc.2 + ∑ w0 ∈ Finset.range n, (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2 * fV (coords5 w)).sum) := by
            intro n; induction n with
            | zero => intro acc; simp
            | succ n ih =>
              intro acc
              rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
                  List.foldl_cons, List.foldl_nil, ih, hstepB, Finset.sum_range_succ, Finset.sum_range_succ]
              ext <;> omega
          rw [cwsByE0Of_eq is0, hfold_all 7 (0, 0)]
          simp only [Nat.zero_add, show (7 : Nat) = D0Of is0 from rfl]
          have hbox := hbox_sum (D0Of is0)
          rw [hbox.1, hbox.2]
          have hrHiE : rHi = D0Of is0 := if_pos heD0
          have hrLoE : rLo = 0 := if_pos heD0
          rw [hrHiE, hrLoE]
          refine ⟨⟨rfl, by simp, fun k hk => hsum_rep (D0Of is0) k hk⟩, ⟨by simp, List.length_replicate, fun k hk => ?_⟩⟩
          rw [splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega)]; simp
        · rw [if_neg (by simp [heD0])]
          have he0_lt : e0 < 7 := by dsimp only [D0Of] at he0 heD0; omega
          set stepF := fun (cnt s : Nat) (ws : List (Nat × Nat × Nat × Nat × Nat)) =>
            ws.foldl (fun ⟨c, a⟩ w =>
              let p1 := if b1 then PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1
                        else PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) (D1Of is0)
              let cV := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 w.2.2.1) w.2.2.2.1
              (c + w.2.2.2.2, a + w.2.2.2.2 * cV ^ v)) (cnt, s)
          have hgoD0 : ∀ (rem : Nat) (hrem : rem ≤ e0) (prev : Nat × Nat),
              let w0 := e0 - rem
              evalDs1ForE0Fast.goD0 oMax e0 stepF w0
                (((List.range 7).map fun i => (cwsOf is0).filter fun w => w.1 == i).drop w0) prev =
              let pLo := (prev.1 + ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + j).map fun w => w.2.2.2.2).sum,
                          prev.2 + ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + j).map fun w => w.2.2.2.2 * fV (coords5 w)).sum)
              let pHi := (pLo.1 + (((cwsOf is0).filter fun w => w.1 == e0).map fun w => w.2.2.2.2).sum,
                          pLo.2 + (((cwsOf is0).filter fun w => w.1 == e0).map fun w => w.2.2.2.2 * fV (coords5 w)).sum)
              ((pHi.1, pHi.2 :: List.replicate oMax 0), (pLo.1, pLo.2 :: List.replicate oMax 0)) := by
            intro rem; induction rem with
            | zero =>
              intro _ prev
              dsimp only
              simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
              rw [drop_eq_cons_get [] _ (k := e0) (by simp [he0_lt]),
                  listGet_map_range [] 7 _ he0_lt]
              unfold evalDs1ForE0Fast.goD0; simp only [beq_self_eq_true, ↓reduceIte]
              dsimp only [stepF]; rw [hstepB]
            | succ rem ih =>
              intro hrem prev
              dsimp only
              set w0 := e0 - (rem + 1)
              have hw0_lt : w0 < e0 := by omega
              have hw01 : w0 + 1 = e0 - rem := by omega
              rw [drop_eq_cons_get [] _ (k := w0) (by simp; omega),
                  listGet_map_range [] 7 _ (by omega)]
              unfold evalDs1ForE0Fast.goD0
              rw [if_neg (by simp; omega)]
              have hst : stepF prev.1 prev.2 ((cwsOf is0).filter fun w => w.1 == w0) =
                  (prev.1 + (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2).sum,
                   prev.2 + (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2 * fV (coords5 w)).sum) := hstepB _ _ _
              rw [hst]
              have hih := ih (by omega) (prev.1 + (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2).sum,
                   prev.2 + (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2 * fV (coords5 w)).sum)
              rw [← hw01] at hih; rw [hih]
              have hs1 : (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2).sum +
                  ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + 1 + j).map fun w => w.2.2.2.2).sum =
                  ∑ j ∈ Finset.range (rem + 1), (((cwsOf is0).filter fun w => w.1 == w0 + j).map fun w => w.2.2.2.2).sum := by
                rw [Finset.sum_range_succ']; simp only [Nat.add_zero]
                rw [Nat.add_comm]; congr 1
                exact Finset.sum_congr rfl fun j _ => by simp only [show w0 + (j + 1) = w0 + 1 + j by omega]
              have hs2 : (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2 * fV (coords5 w)).sum +
                  ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + 1 + j).map fun w => w.2.2.2.2 * fV (coords5 w)).sum =
                  ∑ j ∈ Finset.range (rem + 1), (((cwsOf is0).filter fun w => w.1 == w0 + j).map fun w => w.2.2.2.2 * fV (coords5 w)).sum := by
                rw [Finset.sum_range_succ']; simp only [Nat.add_zero]
                rw [Nat.add_comm]; congr 1
                exact Finset.sum_congr rfl fun j _ => by simp only [show w0 + (j + 1) = w0 + 1 + j by omega]
              rw [show prev.1 + (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2).sum +
                      ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + 1 + j).map fun w => w.2.2.2.2).sum =
                      prev.1 + ∑ j ∈ Finset.range (rem + 1), (((cwsOf is0).filter fun w => w.1 == w0 + j).map fun w => w.2.2.2.2).sum by
                    rw [Nat.add_assoc, hs1],
                  show prev.2 + (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2 * fV (coords5 w)).sum +
                      ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + 1 + j).map fun w => w.2.2.2.2 * fV (coords5 w)).sum =
                      prev.2 + ∑ j ∈ Finset.range (rem + 1), (((cwsOf is0).filter fun w => w.1 == w0 + j).map fun w => w.2.2.2.2 * fV (coords5 w)).sum by
                    rw [Nat.add_assoc, hs2]]
          have h0 := hgoD0 e0 le_rfl (0, 0)
          simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at h0
          rw [cwsByE0Of_eq is0, h0]
          have hlo := hbox_sum e0
          have hhi := hbox_sum (e0 + 1)
          have hhi1 := hhi.1; have hhi2 := hhi.2
          rw [Finset.sum_range_succ] at hhi1 hhi2
          have hrHiE : rHi = e0 + 1 := if_neg heD0
          have hrLoE : rLo = e0 := if_neg heD0
          rw [hrHiE, hrLoE, hhi1, hhi2, hlo.1, hlo.2]
          exact ⟨⟨rfl, by simp, fun k hk => hsum_rep (e0 + 1) k hk⟩, ⟨rfl, by simp, fun k hk => hsum_rep e0 k hk⟩⟩
    · -- mh ∈ {3, 5}: b1 = true, b3 = !b2
      have hm35 : mh = 3 ∨ mh = 5 := by
        rcases hcases with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | simp [b2, b3] at h23
      have hcond1 : ((v == 0) && b2 && b3) = false := by
        rcases hm35 with rfl | rfl <;> simp [b2, b3]
      rw [if_neg (by simp [hcond1]), if_neg h23]
      let fV (t : Nat × Nat × Nat × Nat) : Nat :=
        getGrid4 (pfOf is0) e0 t.2.1 (if b2 then t.2.2.1 else D2Of is0) (if b3 then t.2.2.2 else D3Of is0)
      let fO (t : Nat × Nat × Nat × Nat) : Nat :=
        if b2 then getGrid4 (pfOf is0) e0 t.2.1 t.2.2.1 (D3Of is0)
        else 2 * getGrid4 (pfOf is0) e0 t.2.1 (D2Of is0) (D3Of is0)
      have hmatch (w : RankOf is0) :
          cV1Of is0 e0 mh w = fV (cwTupleR w) ∧ dO1Of is0 e0 mh w = fO (cwTupleR w) := by
        rcases hm35 with rfl | rfl <;> simp [cV1Of, dO1Of, fV, fO, b2, b3]
      set stepB := fun (cnt : Nat) (acc : List Nat) (ws : List (Nat × Nat × Nat × Nat × Nat)) =>
        ws.foldl (fun ⟨c, a⟩ w =>
          let p1 := PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1
          let p2 := PairDPKSplitData.listGet [] p1 (if b2 then w.2.2.1 else D2Of is0)
          let wt := if v == 0 then w.2.2.2.2 else w.2.2.2.2 * (PairDPKSplitData.listGetN p2 (if b3 then w.2.2.2.1 else D3Of is0)) ^ v
          let a' :=
            if wt == 0 then a
            else
              let dv := if b2 then PairDPKSplitData.listGetN p2 (D3Of is0) else 2 * PairDPKSplitData.listGetN p2 (D3Of is0)
              addScalePows wt dv a
          (c + w.2.2.2.2, a')) (cnt, acc)
      have hstepB : ∀ (ws : List (Nat × Nat × Nat × Nat × Nat)) (cnt : Nat) (acc : List Nat),
          acc.length = oMax + 1 →
          let r := stepB cnt acc ws
          r.1 = cnt + (ws.map fun w => w.2.2.2.2).sum ∧ r.2.length = oMax + 1 ∧
          ∀ k ≤ oMax, PairDPKSplitData.listGetN r.2 k =
            PairDPKSplitData.listGetN acc k + (ws.map fun w => w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k)).sum := by
        intro ws; induction ws with
        | nil => intro cnt acc hacc; exact ⟨by simp [stepB], hacc, fun _ _ => by simp [stepB]⟩
        | cons w ws ih =>
          intro cnt acc hacc
          dsimp only [stepB]; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have hwt : (if v == 0 then w.2.2.2.2 else w.2.2.2.2 *
              PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
                (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1)
                (if b2 then w.2.2.1 else D2Of is0)) (if b3 then w.2.2.2.1 else D3Of is0) ^ v) =
              w.2.2.2.2 * fV (coords5 w) ^ v := by
            cases v with | zero => simp | succ v' => simp [fV, coords5, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
          have hdv : (if b2 then PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
                (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1)
                (if b2 then w.2.2.1 else D2Of is0)) (D3Of is0)
              else 2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
                (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1)
                (if b2 then w.2.2.1 else D2Of is0)) (D3Of is0)) = fO (coords5 w) := by
            dsimp only [fO, coords5]; cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
          set a' := if (if v == 0 then w.2.2.2.2 else w.2.2.2.2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
              (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1)
              (if b2 then w.2.2.1 else D2Of is0)) (if b3 then w.2.2.2.1 else D3Of is0) ^ v) == 0 then acc
            else addScalePows (if v == 0 then w.2.2.2.2 else w.2.2.2.2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
              (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1)
              (if b2 then w.2.2.1 else D2Of is0)) (if b3 then w.2.2.2.1 else D3Of is0) ^ v)
              (if b2 then PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
                (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1)
                (if b2 then w.2.2.1 else D2Of is0)) (D3Of is0)
              else 2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
                (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) w.2.1)
                (if b2 then w.2.2.1 else D2Of is0)) (D3Of is0)) acc
          have ha'L : a'.length = oMax + 1 := by
            dsimp only [a']; split_ifs <;> simp [addScalePows_len, hacc]
          have ha'K : ∀ k ≤ oMax, PairDPKSplitData.listGetN a' k =
              PairDPKSplitData.listGetN acc k + w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k) := by
            intro k hk; dsimp only [a']; rw [hwt, hdv]
            by_cases hz : w.2.2.2.2 * fV (coords5 w) ^ v = 0
            · have h0 : w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k) = 0 := by
                rw [← Nat.mul_assoc, hz, Nat.zero_mul]
              simp [hz, h0]
            · have hzf : (w.2.2.2.2 * fV (coords5 w) ^ v == 0) = false := beq_false_of_ne hz
              simp only [hzf, Bool.false_eq_true, ↓reduceIte]
              rw [addScalePows_getN _ _ _ (by omega), Nat.mul_assoc]
          have hih := ih (cnt + w.2.2.2.2) a' ha'L
          refine ⟨by rw [hih.1]; omega, hih.2.1, fun k hk => ?_⟩
          rw [hih.2.2 k hk, ha'K k hk]; omega
      have hbox_sum (r : Nat) :
          (∑ w0 ∈ Finset.range r, (((cwsOf is0).filter (fun w => w.1 == w0)).map fun w => w.2.2.2.2).sum) =
            (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r).card ∧
          ∀ k, (∑ w0 ∈ Finset.range r, (((cwsOf is0).filter (fun w => w.1 == w0)).map fun w => w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k)).sum) =
            ∑ w : RankOf is0, if cwCoordR w f40 < r then cV1Of is0 e0 mh w ^ v * dO1Of is0 e0 mh w ^ k else 0 := by
        refine ⟨?_, fun k => ?_⟩
        · have h1 (w0 : Nat) : (((cwsOf is0).filter (fun w => w.1 == w0)).map fun w => w.2.2.2.2).sum =
              (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 = w0).card := by
            rw [Finset.card_filter]; simpa using (sum_rank_filter_e0_eq is0 w0 (fun _ => 1)).symm
          simp_rw [h1, Finset.card_filter, ← sum_rank_lt_e0_eq]
        · have h1 (w0 : Nat) : (((cwsOf is0).filter (fun w => w.1 == w0)).map fun w => w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k)).sum =
              ∑ w : RankOf is0, if cwCoordR w f40 = w0 then cV1Of is0 e0 mh w ^ v * dO1Of is0 e0 mh w ^ k else 0 := by
            rw [← sum_rank_filter_e0_eq is0 w0 (fun t => fV t ^ v * fO t ^ k)]
            exact Finset.sum_congr rfl fun w _ => by rw [(hmatch w).1, (hmatch w).2]
          simp_rw [h1, ← sum_rank_lt_e0_eq]
      by_cases heD0 : e0 = D0Of is0
      · rw [if_pos (beq_iff_eq.mpr heD0)]
        have hfold_all : ∀ (n : Nat) (acc : Nat × List Nat), acc.2.length = oMax + 1 →
            let r := ((List.range n).map fun w0 => (cwsOf is0).filter fun w => w.1 == w0).foldl
              (fun p ws => stepB p.1 p.2 ws) acc
            r.1 = acc.1 + ∑ w0 ∈ Finset.range n, (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2).sum ∧
            r.2.length = oMax + 1 ∧
            ∀ k ≤ oMax, PairDPKSplitData.listGetN r.2 k =
              PairDPKSplitData.listGetN acc.2 k +
              ∑ w0 ∈ Finset.range n, (((cwsOf is0).filter fun w => w.1 == w0).map fun w => w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k)).sum := by
          intro n; induction n with
          | zero => intro acc hacc; exact ⟨by simp, hacc, fun _ _ => by simp⟩
          | succ n ih =>
            intro acc hacc
            rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hih := ih acc hacc
            set p := ((List.range n).map fun w0 => (cwsOf is0).filter fun w => w.1 == w0).foldl (fun p ws => stepB p.1 p.2 ws) acc
            have hst := hstepB ((cwsOf is0).filter fun w => w.1 == n) p.1 p.2 hih.2.1
            refine ⟨by rw [hst.1, hih.1, Finset.sum_range_succ]; omega, hst.2.1, fun k hk => ?_⟩
            rw [hst.2.2 k hk, hih.2.2 k hk, Finset.sum_range_succ]; omega
        rw [cwsByE0Of_eq is0]
        have hf := hfold_all 7 (0, List.replicate (oMax + 1) 0) List.length_replicate
        have hbox := hbox_sum (D0Of is0)
        have hrHiE : rHi = D0Of is0 := if_pos heD0
        have hrLoE : rLo = 0 := if_pos heD0
        rw [hrHiE, hrLoE]
        refine ⟨⟨by simpa [D0Of, hbox.1] using hf.1, hf.2.1, fun k hk => ?_⟩,
                ⟨by simp, List.length_replicate, fun k hk => ?_⟩⟩
        · have hfk := hf.2.2 k hk
          dsimp only at hfk
          rw [show PairDPKSplitData.listGetN (List.replicate (oMax + 1) 0) k = 0 by
                rw [splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega)], Nat.zero_add] at hfk
          simpa [D0Of, hbox.2 k] using hfk
        · rw [splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega)]; simp
      · rw [if_neg (by simp [heD0])]
        have he0_lt : e0 < 7 := by dsimp only [D0Of] at he0 heD0; omega
        have hgo : ∀ (rem : Nat) (hrem : rem ≤ e0) (prev : Nat × List Nat), prev.2.length = oMax + 1 →
            let w0 := e0 - rem
            let r := evalDs1ForE0Fast.go e0 stepB w0
              (((List.range 7).map fun i => (cwsOf is0).filter fun w => w.1 == i).drop w0) prev
            (r.2.1 = prev.1 + ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + j).map fun w => w.2.2.2.2).sum ∧
             r.2.2.length = oMax + 1 ∧
             ∀ k ≤ oMax, PairDPKSplitData.listGetN r.2.2 k =
               PairDPKSplitData.listGetN prev.2 k +
               ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + j).map fun w => w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k)).sum) ∧
            (r.1.1 = r.2.1 + (((cwsOf is0).filter fun w => w.1 == e0).map fun w => w.2.2.2.2).sum ∧
             r.1.2.length = oMax + 1 ∧
             ∀ k ≤ oMax, PairDPKSplitData.listGetN r.1.2 k =
               PairDPKSplitData.listGetN r.2.2 k +
               (((cwsOf is0).filter fun w => w.1 == e0).map fun w => w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k)).sum) := by
          intro rem; induction rem with
          | zero =>
            intro _ prev hprev
            dsimp only
            simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
            rw [drop_eq_cons_get [] _ (k := e0) (by simp [he0_lt]), listGet_map_range [] 7 _ he0_lt]
            unfold evalDs1ForE0Fast.go; simp only [beq_self_eq_true, ↓reduceIte]
            have hst := hstepB ((cwsOf is0).filter fun w => w.1 == e0) prev.1 prev.2 hprev
            exact ⟨⟨trivial, hprev, fun _ _ => trivial⟩, hst⟩
          | succ rem ih =>
            intro hrem prev hprev
            dsimp only
            set w0 := e0 - (rem + 1)
            have hw0_lt : w0 < e0 := by omega
            have hw01 : w0 + 1 = e0 - rem := by omega
            rw [drop_eq_cons_get [] _ (k := w0) (by simp; omega), listGet_map_range [] 7 _ (by omega)]
            unfold evalDs1ForE0Fast.go; rw [if_neg (by simp; omega)]
            have hst := hstepB ((cwsOf is0).filter fun w => w.1 == w0) prev.1 prev.2 hprev
            have hih := ih (by omega) (stepB prev.1 prev.2 ((cwsOf is0).filter fun w => w.1 == w0)) hst.2.1
            rw [← hw01] at hih
            refine ⟨⟨?_, hih.1.2.1, fun k hk => ?_⟩, hih.2⟩
            · rw [hih.1.1, hst.1, Finset.sum_range_succ']; simp only [Nat.add_zero]
              have hs : ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + (j + 1)).map fun w => w.2.2.2.2).sum =
                  ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + 1 + j).map fun w => w.2.2.2.2).sum :=
                Finset.sum_congr rfl fun j _ => by simp only [show w0 + (j + 1) = w0 + 1 + j by omega]
              rw [hs]; omega
            · rw [hih.1.2.2 k hk, hst.2.2 k hk, Finset.sum_range_succ']; simp only [Nat.add_zero]
              have hs : ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + (j + 1)).map fun w => w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k)).sum =
                  ∑ j ∈ Finset.range rem, (((cwsOf is0).filter fun w => w.1 == w0 + 1 + j).map fun w => w.2.2.2.2 * (fV (coords5 w) ^ v * fO (coords5 w) ^ k)).sum :=
                Finset.sum_congr rfl fun j _ => by simp only [show w0 + (j + 1) = w0 + 1 + j by omega]
              rw [hs]; omega
        rw [cwsByE0Of_eq is0]
        have h0 := hgo e0 le_rfl (0, List.replicate (oMax + 1) 0) List.length_replicate
        simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at h0
        have hlo := hbox_sum e0
        have hhi := hbox_sum (e0 + 1)
        have hrHiE : rHi = e0 + 1 := if_neg heD0
        have hrLoE : rLo = e0 := if_neg heD0
        rw [hrHiE, hrLoE]
        refine ⟨⟨?_, h0.2.2.1, fun k hk => ?_⟩, ⟨?_, h0.1.2.1, fun k hk => ?_⟩⟩
        · rw [h0.2.1, h0.1.1, ← hhi.1, Finset.sum_range_succ]
        · rw [h0.2.2.2 k hk, h0.1.2.2 k hk, splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega),
              Nat.zero_add, ← hhi.2 k, Finset.sum_range_succ]
        · rw [h0.1.1, hlo.1]
        · rw [h0.1.2.2 k hk, splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega), Nat.zero_add, hlo.2 k]

theorem evalDs1Nat_spec (is0 : Bool) (v1 v2 oMax : Nat) (ho : oMax ≤ 6) :
    let res := evalDs1Nat (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) (cwsByE0Of is0) v1 v2 oMax
    res.length = 128 ∧
    ∀ mu < 2, ∀ m1h < 8, ∀ m2h < 8,
      (PairDPKSplitData.listGet [] res (mu * 64 + m1h * 8 + m2h)).length = oMax + 1 ∧
      ∀ o ≤ oMax,
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] res (mu * 64 + m1h * 8 + m2h)) o =
          TMath is0 f41 mu m1h m2h v1 v2 o := by
  dsimp only
  unfold evalDs1Nat
  set z0 := List.replicate (oMax + 1) 0
  set s1_0 := (List.range 8).map fun mh =>
    if ((mh &&& 1) != 0) && decide (v2 > 0) then (0, z0)
    else (evalDs1ForE0Fast (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (cwsByE0Of is0) v1 oMax (D0Of is0) mh).1
  set s2_0 := if v1 == v2 then s1_0 else (List.range 8).map fun mh =>
    if ((mh &&& 1) != 0) && decide (v1 > 0) then (0, z0)
    else (evalDs1ForE0Fast (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (cwsByE0Of is0) v2 oMax (D0Of is0) mh).1
  set t0 := (List.range 8).flatMap fun m1h =>
    let b1 := (m1h &&& 1) != 0
    let p1 := PairDPKSplitData.listGet (0, z0) s1_0 m1h
    (List.range 8).map fun m2h =>
      let b2 := (m2h &&& 1) != 0
      let p2 := PairDPKSplitData.listGet (0, z0) s2_0 m2h
      shiftC0FastN oMax (8 * NOf is0) (combineSides v1 v2 oMax p1 p2 b1 b2)
  have ht0_len : t0.length = 64 := by simp [t0, List.length_flatMap]
  -- Spec for `t0` (mu = 0)
  have ht0_spec : ∀ m1h < 8, ∀ m2h < 8,
      (PairDPKSplitData.listGet [] t0 (m1h * 8 + m2h)).length = oMax + 1 ∧
      ∀ o ≤ oMax,
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] t0 (m1h * 8 + m2h)) o =
          TMath is0 f41 0 m1h m2h v1 v2 o := by
    intro m1h hm1 m2h hm2
    rw [splitListGet_eq, listGet_flatMap_range [] 8 8 _ (fun _ _ => by simp) hm1 hm2,
        listGet_map_range [] 8 _ hm2]
    have hp1 : ¬ (((m1h &&& 1) != 0) = true ∧ v2 > 0) →
        (PairDPKSplitData.listGet (0, z0) s1_0 m1h).1 = (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < D0Of is0).card ∧
        (PairDPKSplitData.listGet (0, z0) s1_0 m1h).2.length = oMax + 1 ∧
        ∀ k ≤ oMax, PairDPKSplitData.listGetN (PairDPKSplitData.listGet (0, z0) s1_0 m1h).2 k =
          ∑ w : RankOf is0, if cwCoordR w f40 < D0Of is0 then cV1Of is0 (D0Of is0) m1h w ^ v1 * dO1Of is0 (D0Of is0) m1h w ^ k else 0 := by
      intro hnot
      have hcond : (((m1h &&& 1) != 0) && decide (v2 > 0)) = false := by
        cases hb : ((m1h &&& 1) != 0)
        · rfl
        · simp only [Bool.true_and, decide_eq_false_iff_not]; exact fun hv => hnot ⟨hb, hv⟩
      rw [splitListGet_eq, listGet_map_range (0, z0) 8 _ hm1, hcond]
      simpa using (evalDs1ForE0Fast_spec is0 v1 oMax (D0Of is0) m1h le_rfl hm1).1
    have hp2 : ¬ (((m2h &&& 1) != 0) = true ∧ v1 > 0) →
        (PairDPKSplitData.listGet (0, z0) s2_0 m2h).1 = (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < D0Of is0).card ∧
        (PairDPKSplitData.listGet (0, z0) s2_0 m2h).2.length = oMax + 1 ∧
        ∀ k ≤ oMax, PairDPKSplitData.listGetN (PairDPKSplitData.listGet (0, z0) s2_0 m2h).2 k =
          ∑ w : RankOf is0, if cwCoordR w f40 < D0Of is0 then cV1Of is0 (D0Of is0) m2h w ^ v2 * dO1Of is0 (D0Of is0) m2h w ^ k else 0 := by
      intro hnot
      have hcond : (((m2h &&& 1) != 0) && decide (v1 > 0)) = false := by
        cases hb : ((m2h &&& 1) != 0)
        · rfl
        · simp only [Bool.true_and, decide_eq_false_iff_not]; exact fun hv => hnot ⟨hb, hv⟩
      have hget : PairDPKSplitData.listGet (0, z0) s2_0 m2h =
          (evalDs1ForE0Fast (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (cwsByE0Of is0) v2 oMax (D0Of is0) m2h).1 := by
        dsimp only [s2_0]; by_cases heq : v1 = v2
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte, s1_0]
          rw [splitListGet_eq, listGet_map_range (0, z0) 8 _ hm2, hcond]; rfl
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
          rw [splitListGet_eq, listGet_map_range (0, z0) 8 _ hm2, hcond]; rfl
      rw [hget]
      simpa using (evalDs1ForE0Fast_spec is0 v2 oMax (D0Of is0) m2h le_rfl hm2).1
    have hcb := combineSides_spec (fun w : RankOf is0 => cwCoordR w f40 < D0Of is0)
      (fun w : RankOf is0 => cwCoordR w f40 < D0Of is0)
      (cV1Of is0 (D0Of is0) m1h) (dO1Of is0 (D0Of is0) m1h)
      (cV1Of is0 (D0Of is0) m2h) (dO1Of is0 (D0Of is0) m2h)
      ((m1h &&& 1) != 0) ((m2h &&& 1) != 0) v1 v2 oMax ho
      (PairDPKSplitData.listGet (0, z0) s1_0 m1h) (PairDPKSplitData.listGet (0, z0) s2_0 m2h) hp1 hp2
    have hsh := shiftC0FastN_spec oMax (8 * NOf is0) ho _ hcb.1
    refine ⟨hsh.1, fun o ho' => ?_⟩
    rw [hsh.2 o ho']
    have hrew : ∀ k ∈ Finset.range (o + 1),
        o.choose k * (8 * NOf is0) ^ k *
          PairDPKSplitData.listGetN (combineSides v1 v2 oMax
            (PairDPKSplitData.listGet (0, z0) s1_0 m1h)
            (PairDPKSplitData.listGet (0, z0) s2_0 m2h) ((m1h &&& 1) != 0) ((m2h &&& 1) != 0)) (o - k) =
        ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
          (if (m2h &&& 1) != 0 then 0 else cV1Of is0 (D0Of is0) m1h w1) ^ v1 *
          (if (m1h &&& 1) != 0 then 0 else cV1Of is0 (D0Of is0) m2h w2) ^ v2 *
          (o.choose k * (8 * NOf is0) ^ k *
            ((if (m2h &&& 1) != 0 then 0 else dO1Of is0 (D0Of is0) m1h w1) +
             (if (m1h &&& 1) != 0 then 0 else dO1Of is0 (D0Of is0) m2h w2)) ^ (o - k)) := by
      intro k hk
      rw [hcb.2 (o - k) (by have := Finset.mem_range.mp hk; omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w2 _ => ?_
      rw [if_pos ⟨(cwCoordR_lt is0 w1).1, (cwCoordR_lt is0 w2).1⟩]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    unfold TMath; dsimp only
    refine Finset.sum_congr rfl fun w1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w2 _ => ?_
    rw [← Finset.mul_sum, cVSide_ds1_eq is0 0 m1h (by omega), cVSide_ds1_eq is0 0 m2h (by omega),
        dOSide_ds1_eq is0 0 m1h (by omega), dOSide_ds1_eq is0 0 m2h (by omega),
        c0Shared_ds1_eq is0 0 (by omega)]
    simp only [↓reduceIte]
    congr 1
    rw [trinomial_pow]
    refine Finset.sum_congr rfl fun k0 hk0 => ?_
    congr 1; rw [add_pow]; simp only [Nat.cast_id]
    exact Finset.sum_congr rfl fun k1 _ => by ring
  -- Spec for `t1` (mu = 1)
  let stepFn := fun (acc : List (List Nat)) (e0 : Nat) =>
    let s1 := (List.range 8).map fun mh =>
      if ((mh &&& 1) != 0) && decide (v2 > 0) then ((0, z0), (0, z0))
      else evalDs1ForE0Fast (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (cwsByE0Of is0) v1 oMax e0 mh
    let s2 := if v1 == v2 then s1 else (List.range 8).map fun mh =>
      if ((mh &&& 1) != 0) && decide (v1 > 0) then ((0, z0), (0, z0))
      else evalDs1ForE0Fast (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (cwsByE0Of is0) v2 oMax e0 mh
    let step := (List.range 8).flatMap fun m1h =>
      let b1 := (m1h &&& 1) != 0
      let ⟨p1c, p1p⟩ := PairDPKSplitData.listGet ((0, z0), (0, z0)) s1 m1h
      (List.range 8).map fun m2h =>
        let b2 := (m2h &&& 1) != 0
        if (b2 && decide (v1 > 0)) || (b1 && decide (v2 > 0)) then z0
        else
          let ⟨p2c, p2p⟩ := PairDPKSplitData.listGet ((0, z0), (0, z0)) s2 m2h
          let addN := combineSides v1 v2 oMax p1c p2c b1 b2
          if e0 == 0 then addN else subVecN addN (combineSides v1 v2 oMax p1p p2p b1 b2)
    (List.zip acc step).map fun ⟨a, b⟩ => addVecN a b
  have ht1_fold : ∀ (n : Nat) (hn : n ≤ D0Of is0),
      let r := (List.range n).foldl stepFn (List.replicate 64 z0)
      r.length = 64 ∧ (∀ x ∈ r, x.length = oMax + 1) ∧
      ∀ m1h < 8, ∀ m2h < 8, ∀ o ≤ oMax,
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] r (m1h * 8 + m2h)) o =
          ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
            if max (cwCoordR w1 f40) (cwCoordR w2 f40) < n then
              let e0 := max (cwCoordR w1 f40) (cwCoordR w2 f40)
              (if (m2h &&& 1) != 0 then 0 else cV1Of is0 e0 m1h w1) ^ v1 *
              (if (m1h &&& 1) != 0 then 0 else cV1Of is0 e0 m2h w2) ^ v2 *
              ((if (m2h &&& 1) != 0 then 0 else dO1Of is0 e0 m1h w1) +
               (if (m1h &&& 1) != 0 then 0 else dO1Of is0 e0 m2h w2)) ^ o
            else 0 := by
    intro n; induction n with
    | zero =>
      intro _
      dsimp only
      rw [List.range_zero, List.foldl_nil]
      refine ⟨List.length_replicate, fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; exact List.length_replicate,
        fun m1h hm1 m2h hm2 o ho' => ?_⟩
      rw [splitListGet_eq, listGet_replicate [] z0 64 (by omega), splitListGetN_eq,
          listGetN_replicate 0 (oMax + 1) (by omega)]; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hih := ih (by omega)
      dsimp only [stepFn]
      set s1 := (List.range 8).map fun mh =>
        if ((mh &&& 1) != 0) && decide (v2 > 0) then ((0, z0), (0, z0))
        else evalDs1ForE0Fast (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (cwsByE0Of is0) v1 oMax n mh
      set s2 := if v1 == v2 then s1 else (List.range 8).map fun mh =>
        if ((mh &&& 1) != 0) && decide (v1 > 0) then ((0, z0), (0, z0))
        else evalDs1ForE0Fast (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (cwsByE0Of is0) v2 oMax n mh
      set step := (List.range 8).flatMap fun m1h =>
        let b1 := (m1h &&& 1) != 0
        let ⟨p1c, p1p⟩ := PairDPKSplitData.listGet ((0, z0), (0, z0)) s1 m1h
        (List.range 8).map fun m2h =>
          let b2 := (m2h &&& 1) != 0
          if (b2 && decide (v1 > 0)) || (b1 && decide (v2 > 0)) then z0
          else
            let ⟨p2c, p2p⟩ := PairDPKSplitData.listGet ((0, z0), (0, z0)) s2 m2h
            let addN := combineSides v1 v2 oMax p1c p2c b1 b2
            if n == 0 then addN else subVecN addN (combineSides v1 v2 oMax p1p p2p b1 b2)
      have hstep_each : ∀ m1h < 8, ∀ m2h < 8,
          let v_ij := PairDPKSplitData.listGet [] step (m1h * 8 + m2h)
          v_ij.length = oMax + 1 ∧
          ∀ o ≤ oMax, PairDPKSplitData.listGetN v_ij o =
            ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
              if max (cwCoordR w1 f40) (cwCoordR w2 f40) = n then
                (if (m2h &&& 1) != 0 then 0 else cV1Of is0 n m1h w1) ^ v1 *
                (if (m1h &&& 1) != 0 then 0 else cV1Of is0 n m2h w2) ^ v2 *
                ((if (m2h &&& 1) != 0 then 0 else dO1Of is0 n m1h w1) +
                 (if (m1h &&& 1) != 0 then 0 else dO1Of is0 n m2h w2)) ^ o
              else 0 := by
        intro m1h hm1 m2h hm2
        dsimp only [step]
        rw [splitListGet_eq, listGet_flatMap_range [] 8 8 _ (fun _ _ => by simp) hm1 hm2,
            listGet_map_range [] 8 _ hm2]
        by_cases hkill : ((((m2h &&& 1) != 0) && decide (v1 > 0)) || (((m1h &&& 1) != 0) && decide (v2 > 0))) = true
        · rw [if_pos hkill]
          refine ⟨List.length_replicate, fun o ho' => ?_⟩
          rw [splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega)]
          symm; refine Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun w2 _ => ?_
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hkill
          by_cases h : max (cwCoordR w1 f40) (cwCoordR w2 f40) = n
          · rw [if_pos h]
            rcases hkill with ⟨hb2, hv1⟩ | ⟨hb1, hv2⟩
            · rw [hb2]; simp [zero_pow (by omega : v1 ≠ 0)]
            · rw [hb1]; simp [zero_pow (by omega : v2 ≠ 0)]
          · exact if_neg h
        · rw [if_neg hkill]
          have hnot1 : ¬ (((m1h &&& 1) != 0) = true ∧ v2 > 0) := fun h => hkill (by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact Or.inr h)
          have hnot2 : ¬ (((m2h &&& 1) != 0) = true ∧ v1 > 0) := fun h => hkill (by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact Or.inl h)
          have hneD0 : n ≠ D0Of is0 := by omega
          have hget1 : PairDPKSplitData.listGet ((0, z0), (0, z0)) s1 m1h =
              evalDs1ForE0Fast (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (cwsByE0Of is0) v1 oMax n m1h := by
            have hc : (((m1h &&& 1) != 0) && decide (v2 > 0)) = false := by
              cases hb : ((m1h &&& 1) != 0); rfl; simp only [Bool.true_and, decide_eq_false_iff_not]; exact fun hv => hnot1 ⟨hb, hv⟩
            dsimp only [s1]; rw [splitListGet_eq, listGet_map_range _ 8 _ hm1, hc]; rfl
          have hget2 : PairDPKSplitData.listGet ((0, z0), (0, z0)) s2 m2h =
              evalDs1ForE0Fast (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (cwsByE0Of is0) v2 oMax n m2h := by
            have hc : (((m2h &&& 1) != 0) && decide (v1 > 0)) = false := by
              cases hb : ((m2h &&& 1) != 0); rfl; simp only [Bool.true_and, decide_eq_false_iff_not]; exact fun hv => hnot2 ⟨hb, hv⟩
            dsimp only [s2]; by_cases heq : v1 = v2
            · subst heq; simp only [beq_self_eq_true, ↓reduceIte, s1]
              rw [splitListGet_eq, listGet_map_range _ 8 _ hm2, hc]; rfl
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
              rw [splitListGet_eq, listGet_map_range _ 8 _ hm2, hc]; rfl
          rw [hget1, hget2]
          have hsp1 := evalDs1ForE0Fast_spec is0 v1 oMax n m1h (by omega) hm1
          have hsp2 := evalDs1ForE0Fast_spec is0 v2 oMax n m2h (by omega) hm2
          simp only [hneD0, ↓reduceIte] at hsp1 hsp2
          have hcbHi := combineSides_spec (fun w : RankOf is0 => cwCoordR w f40 < n + 1)
            (fun w : RankOf is0 => cwCoordR w f40 < n + 1)
            (cV1Of is0 n m1h) (dO1Of is0 n m1h) (cV1Of is0 n m2h) (dO1Of is0 n m2h)
            ((m1h &&& 1) != 0) ((m2h &&& 1) != 0) v1 v2 oMax ho _ _ (fun _ => hsp1.1) (fun _ => hsp2.1)
          have hcbLo := combineSides_spec (fun w : RankOf is0 => cwCoordR w f40 < n)
            (fun w : RankOf is0 => cwCoordR w f40 < n)
            (cV1Of is0 n m1h) (dO1Of is0 n m1h) (cV1Of is0 n m2h) (dO1Of is0 n m2h)
            ((m1h &&& 1) != 0) ((m2h &&& 1) != 0) v1 v2 oMax ho _ _ (fun _ => hsp1.2) (fun _ => hsp2.2)
          by_cases hn0 : n = 0
          · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
            refine ⟨hcbHi.1, fun o ho' => ?_⟩
            rw [hcbHi.2 o ho']
            refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
            have hiff : (cwCoordR w1 f40 < 1 ∧ cwCoordR w2 f40 < 1) ↔ max (cwCoordR w1 f40) (cwCoordR w2 f40) = 0 := by omega
            simp only [hiff]
          · have hnf : (n == 0) = false := beq_false_of_ne hn0
            simp only [hnf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by rw [subVecN_len _ _ (hcbHi.1.trans hcbLo.1.symm), hcbHi.1], fun o ho' => ?_⟩
            rw [subVecN_getN _ _ (hcbHi.1.trans hcbLo.1.symm) (by omega), hcbHi.2 o ho', hcbLo.2 o ho']
            have hsplit : (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                if cwCoordR w1 f40 < n + 1 ∧ cwCoordR w2 f40 < n + 1 then
                  (if (m2h &&& 1) != 0 then 0 else cV1Of is0 n m1h w1) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else cV1Of is0 n m2h w2) ^ v2 *
                  ((if (m2h &&& 1) != 0 then 0 else dO1Of is0 n m1h w1) +
                   (if (m1h &&& 1) != 0 then 0 else dO1Of is0 n m2h w2)) ^ o else 0) =
                (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                if cwCoordR w1 f40 < n ∧ cwCoordR w2 f40 < n then
                  (if (m2h &&& 1) != 0 then 0 else cV1Of is0 n m1h w1) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else cV1Of is0 n m2h w2) ^ v2 *
                  ((if (m2h &&& 1) != 0 then 0 else dO1Of is0 n m1h w1) +
                   (if (m1h &&& 1) != 0 then 0 else dO1Of is0 n m2h w2)) ^ o else 0) +
                (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                if max (cwCoordR w1 f40) (cwCoordR w2 f40) = n then
                  (if (m2h &&& 1) != 0 then 0 else cV1Of is0 n m1h w1) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else cV1Of is0 n m2h w2) ^ v2 *
                  ((if (m2h &&& 1) != 0 then 0 else dO1Of is0 n m1h w1) +
                   (if (m1h &&& 1) != 0 then 0 else dO1Of is0 n m2h w2)) ^ o else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun w1 _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun w2 _ => ?_
              by_cases h1 : cwCoordR w1 f40 < n ∧ cwCoordR w2 f40 < n
              · have hA : cwCoordR w1 f40 < n + 1 ∧ cwCoordR w2 f40 < n + 1 := by omega
                have hB : ¬ max (cwCoordR w1 f40) (cwCoordR w2 f40) = n := by omega
                rw [if_pos hA, if_pos h1, if_neg hB, Nat.add_zero]
              · by_cases h2 : max (cwCoordR w1 f40) (cwCoordR w2 f40) = n
                · have hA : cwCoordR w1 f40 < n + 1 ∧ cwCoordR w2 f40 < n + 1 := by omega
                  rw [if_pos hA, if_neg h1, if_pos h2, Nat.zero_add]
                · have hA : ¬ (cwCoordR w1 f40 < n + 1 ∧ cwCoordR w2 f40 < n + 1) := by omega
                  rw [if_neg hA, if_neg h1, if_neg h2]
            omega
      have hstep_len : step.length = 64 := by simp [step, List.length_flatMap]
      have hstep_mem : ∀ x ∈ step, x.length = oMax + 1 := by
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨m1h, hm1, hx2⟩
        rcases List.mem_map.mp hx2 with ⟨m2h, hm2, rfl⟩
        have hm1' := List.mem_range.mp hm1; have hm2' := List.mem_range.mp hm2
        have h := (hstep_each m1h hm1' m2h hm2').1
        rw [splitListGet_eq, listGet_flatMap_range [] 8 8 _ (fun _ _ => by simp) hm1' hm2',
            listGet_map_range [] 8 _ hm2'] at h
        exact h
      have hzip := zip_addVecN_spec 64 oMax _ step hih.1 hstep_len hih.2.1 hstep_mem
      refine ⟨hzip.1, hzip.2.1, fun m1h hm1 m2h hm2 o ho' => ?_⟩
      rw [hzip.2.2 (m1h * 8 + m2h) (by omega) o ho', hih.2.2 m1h hm1 m2h hm2 o ho',
          (hstep_each m1h hm1 m2h hm2).2 o ho', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      by_cases h1 : max (cwCoordR w1 f40) (cwCoordR w2 f40) < n
      · have h2 : ¬ max (cwCoordR w1 f40) (cwCoordR w2 f40) = n := by omega
        have h3 : max (cwCoordR w1 f40) (cwCoordR w2 f40) < n + 1 := by omega
        rw [if_pos h3, if_pos h1, if_neg h2, Nat.add_zero]
      · by_cases h2 : max (cwCoordR w1 f40) (cwCoordR w2 f40) = n
        · have h3 : max (cwCoordR w1 f40) (cwCoordR w2 f40) < n + 1 := by omega
          rw [if_pos h3, if_neg h1, if_pos h2, Nat.zero_add]; simp only [h2]
        · have h3 : ¬ max (cwCoordR w1 f40) (cwCoordR w2 f40) < n + 1 := by omega
          rw [if_neg h3, if_neg h1, if_neg h2]
  have ht1 := ht1_fold (D0Of is0) le_rfl
  refine ⟨by rw [List.length_append, ht0_len, ht1.1], fun mu hmu m1h hm1 m2h hm2 => ?_⟩
  interval_cases mu
  · rw [splitListGet_eq, listGet_append_left [] t0 _ (by omega), ← splitListGet_eq]
    simpa using ht0_spec m1h hm1 m2h hm2
  · rw [splitListGet_eq, listGet_append_right [] t0 _ (by omega), ht0_len,
        show 1 * 64 + m1h * 8 + m2h - 64 = m1h * 8 + m2h by omega]
    refine ⟨ht1.2.1 _ (listGet_mem [] _ (by rw [ht1.1]; omega)), fun o ho' => ?_⟩
    rw [← splitListGet_eq, ht1.2.2 m1h hm1 m2h hm2 o ho']
    unfold TMath; dsimp only
    refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
    have hlt : max (cwCoordR w1 f40) (cwCoordR w2 f40) < D0Of is0 :=
      max_lt (cwCoordR_lt is0 w1).1 (cwCoordR_lt is0 w2).1
    rw [if_pos hlt, cVSide_ds1_eq is0 1 m1h (by omega), cVSide_ds1_eq is0 1 m2h (by omega),
        dOSide_ds1_eq is0 1 m1h (by omega), dOSide_ds1_eq is0 1 m2h (by omega),
        c0Shared_ds1_eq is0 1 (by omega)]
    simp


end ClassicalKSplitCert

end ShrincsGolfCandidate.M167_2832.PairDPKSplitCert
