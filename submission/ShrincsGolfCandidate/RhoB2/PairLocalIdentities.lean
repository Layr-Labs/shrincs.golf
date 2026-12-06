import ShrincsGolfCandidate.RhoB2.PairTree
import ShrincsGolfCandidate.RhoB2.PairLocal

/-!
# RHO-B2 · local cover identities (exact combinatorics on the BGS tree)

1. **`f2` max identity** (`cov_pair_same_leaf_iff`, `locf2_eq_max`): two targets at the SAME leaf with
   digit vectors `x1`, `x2` are both covered by a prior family iff the single virtual target with the
   coordinatewise maximum `x1 ⊔ x2` is covered.  Hence `locf2 n ℓ v = ∑_{e1,e2} gcnt n ℓ v (dig e1 ⊔ dig e2)`.
2. **`J` per-coordinate max identity** (`cov_pair_split_iff`, `locJ_eq_split`): targets at leaves
   `ℓ1`, `ℓ2` diverging at depth `d`: both covered iff
   * shared coordinates `i < d`: covered for the virtual target `(ℓ1, x1 ⊔ x2)` (same opening rule
     for both targets: `opened(e1_i) ∧ opened(e2_i) ↔ opened(max)`);
   * coordinate `d`: automatic (each target's leaf prior diverges at `d` from the other target);
   * coordinates `i > d`: each target separately, and the two tails use DISJOINT priors
     (`tail_side1`, `tail_side2`: they lie in opposite depth-`(d+1)` subtrees).
3. **`F3` cross-visitor identity**: the single-target cover count with `v` priors at the target leaf
   and `x` priors pinned at a leaf diverging at depth `d` is a function of `(n, v, x, d)` only
   (`locF_depth_invariant`, via leaf-tree automorphisms); likewise `locf`, `locf2`, `locJ`.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

/-! ### Digit-vector targets -/

/-- Coordinatewise maximum of two digit vectors. -/
def vmax (x1 x2 : Fin 7 → ℕ) : Fin 7 → ℕ := fun i => max (x1 i) (x2 i)

/-- One-layer cover of a digit-vector target by a digit-level prior family. -/
def covV {ι : Type*} (t : Fin 64 × (Fin 7 → ℕ)) (p : ι → Fin 64 × (Fin 7 → ℕ)) : Prop :=
  ∀ i : Fin 7, ∃ a, reqV t (p a) i

/-- `reqV` is antitone in the target digit (threshold rule). -/
theorem reqV_mono_digit (ℓ : Fin 64) (x x' : Fin 7 → ℕ) (y : Fin 64 × (Fin 7 → ℕ)) (i : Fin 7)
    (hx : x i ≤ x' i) (h : reqV (ℓ, x') y i) : reqV (ℓ, x) y i := by
  unfold reqV at h ⊢
  by_cases hi : i.val < 6
  · simp only [hi, ↓reduceDIte] at h ⊢
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, le_trans hx h2⟩
  · simp only [hi, ↓reduceDIte] at h ⊢
    exact ⟨h.1, le_trans hx h.2⟩

/-- Per-coordinate max: for targets on the same leaf, `opened(x1_i) ∧ opened(x2_i) ↔ opened(max)`. -/
theorem exists_req_max {ι : Type*} (ℓ : Fin 64) (x1 x2 : Fin 7 → ℕ) (p : ι → Fin 64 × (Fin 7 → ℕ))
    (i : Fin 7) :
    ((∃ a, reqV (ℓ, x1) (p a) i) ∧ (∃ a, reqV (ℓ, x2) (p a) i)) ↔ ∃ a, reqV (ℓ, vmax x1 x2) (p a) i := by
  constructor
  · rintro ⟨⟨a1, h1⟩, ⟨a2, h2⟩⟩
    rcases le_total (x2 i) (x1 i) with h | h
    · refine ⟨a1, reqV_mono_digit ℓ (vmax x1 x2) x1 (p a1) i (by simp [vmax, h]) h1⟩
    · refine ⟨a2, reqV_mono_digit ℓ (vmax x1 x2) x2 (p a2) i (by simp [vmax, h]) h2⟩
  · rintro ⟨a, h⟩
    exact ⟨⟨a, reqV_mono_digit ℓ x1 (vmax x1 x2) (p a) i (le_max_left _ _) h⟩,
      ⟨a, reqV_mono_digit ℓ x2 (vmax x1 x2) (p a) i (le_max_right _ _) h⟩⟩

/-- **`f2` max identity.** -/
theorem cov_pair_same_leaf_iff {ι : Type*} (ℓ : Fin 64) (x1 x2 : Fin 7 → ℕ) (p : ι → Fin 64 × (Fin 7 → ℕ)) :
    (covV (ℓ, x1) p ∧ covV (ℓ, x2) p) ↔ covV (ℓ, vmax x1 x2) p := by
  unfold covV
  constructor
  · rintro ⟨h1, h2⟩ i; exact (exists_req_max ℓ x1 x2 p i).mp ⟨h1 i, h2 i⟩
  · intro h; exact ⟨fun i => ((exists_req_max ℓ x1 x2 p i).mpr (h i)).1,
      fun i => ((exists_req_max ℓ x1 x2 p i).mpr (h i)).2⟩

section Counts

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

/-- Digit-level view of a (leaf, codeword) prior family. -/
def digP {ι : Type*} (p : ι → LR C) : ι → Fin 64 × (Fin 7 → ℕ) := fun a => ((p a).1, dig (p a).2)

theorem covAll_iff_covV {ι : Type*} (t : LR C) (p : ι → LR C) :
    covAll dig t p ↔ covV (t.1, dig t.2) (digP dig p) := Iff.rfl

instance {ι : Type*} [Fintype ι] (t : Fin 64 × (Fin 7 → ℕ)) (p : ι → Fin 64 × (Fin 7 → ℕ)) :
    Decidable (covV t p) := by unfold covV; infer_instance

/-- Single virtual-target count with digit vector `x` (the `g(x)` of `RHO_BREAKTHROUGH.md` §1). -/
def gcnt (n : ℕ) (ℓ : Fin 64) (v : ℕ) (x : Fin 7 → ℕ) : ℕ :=
  ∑ p : Fin n → LR C, if hitL p ℓ = v ∧ covV (ℓ, x) (digP dig p) then 1 else 0

/-- `f` as a sum of virtual-target counts. -/
theorem locf_eq_g (n : ℕ) (ℓ : Fin 64) (v : ℕ) : locf dig n ℓ v = ∑ e : C, gcnt dig n ℓ v (dig e) := by
  unfold locf gcnt
  rw [Fintype.sum_prod_type]
  rfl

/-- **`f2` max identity, count form**: `f2 = ∑_{e1,e2} g(max(e1,e2))`. -/
theorem locf2_eq_max (n : ℕ) (ℓ : Fin 64) (v : ℕ) :
    locf2 dig n ℓ v = ∑ e1 : C, ∑ e2 : C, gcnt dig n ℓ v (vmax (dig e1) (dig e2)) := by
  unfold locf2 locJ gcnt
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e1 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e2 _
  apply Finset.sum_congr rfl; intro p _
  have h := cov_pair_same_leaf_iff ℓ (dig e1) (dig e2) (digP dig p)
  by_cases hh : hitL p ℓ = v
  · by_cases hc : covV (ℓ, vmax (dig e1) (dig e2)) (digP dig p)
    · rw [if_pos ⟨hh, hh, (h.mpr hc).1, (h.mpr hc).2⟩, if_pos ⟨hh, hc⟩]
    · rw [if_neg (fun h' => hc (h.mp ⟨h'.2.2.1, h'.2.2.2⟩)), if_neg (fun h' => hc h'.2)]
  · rw [if_neg (fun h' => hh h'.1), if_neg (fun h' => hh h'.1)]

end Counts

/-! ### `J`: two leaves diverging at depth `d` -/

theorem sharesPrefix_trans {j : ℕ} {a b c : Fin 64} (h1 : sharesPrefix j a b) (h2 : sharesPrefix j b c) :
    sharesPrefix j a c := by unfold sharesPrefix at *; rw [h1, h2]

/-- Below the LCA depth both targets see every prior through the same tree relations. -/
theorem sharesPrefix_iff_of_lca {d : Fin 6} {ℓ1 ℓ2 : Fin 64} (hd : divergesAt d ℓ2 ℓ1) (y : Fin 64)
    (j : ℕ) (hj : j ≤ d.val) : sharesPrefix j y ℓ1 ↔ sharesPrefix j y ℓ2 := by
  have h12 : sharesPrefix j ℓ2 ℓ1 := sharesPrefix_mono hj (by omega) hd.1
  constructor
  · intro h; exact sharesPrefix_trans h ((sharesPrefix_symm j ℓ2 ℓ1).mp h12)
  · intro h; exact sharesPrefix_trans h h12

theorem reqV_shared_coord {d : Fin 6} {ℓ1 ℓ2 : Fin 64} (hd : divergesAt d ℓ2 ℓ1) (x : Fin 7 → ℕ)
    (y : Fin 64 × (Fin 7 → ℕ)) (i : Fin 7) (hi : i.val < d.val) :
    reqV (ℓ2, x) y i ↔ reqV (ℓ1, x) y i := by
  have hi6 : i.val < 6 := by omega
  unfold reqV
  simp only [hi6, ↓reduceDIte]
  unfold divergesAt
  simp only
  rw [sharesPrefix_iff_of_lca hd y.1 i.val (by omega), sharesPrefix_iff_of_lca hd y.1 (i.val + 1) (by omega)]

/-- The leaf requirement of one target forces a prior that opens the other's depth-`d` edge. -/
theorem reqV_lca_of_leaf {d : Fin 6} {ℓ1 ℓ2 : Fin 64} (hd : divergesAt d ℓ2 ℓ1) (x x' : Fin 7 → ℕ)
    (y : Fin 64 × (Fin 7 → ℕ)) (h : reqV (ℓ2, x') y ⟨6, by decide⟩) : reqV (ℓ1, x) y ⟨d.val, by omega⟩ := by
  unfold reqV at h ⊢
  simp only [lt_self_iff_false, ↓reduceDIte] at h
  simp only [d.isLt, ↓reduceDIte]
  left
  rw [h.1]; exact hd

/-- **`J` per-coordinate max identity.** -/
theorem cov_pair_split_iff {ι : Type*} {d : Fin 6} {ℓ1 ℓ2 : Fin 64} (hd : divergesAt d ℓ2 ℓ1)
    (x1 x2 : Fin 7 → ℕ) (p : ι → Fin 64 × (Fin 7 → ℕ)) :
    (covV (ℓ1, x1) p ∧ covV (ℓ2, x2) p) ↔
      ((∀ i : Fin 7, i.val < d.val → ∃ a, reqV (ℓ1, vmax x1 x2) (p a) i) ∧
        (∀ i : Fin 7, d.val < i.val → ∃ a, reqV (ℓ1, x1) (p a) i) ∧
        (∀ i : Fin 7, d.val < i.val → ∃ a, reqV (ℓ2, x2) (p a) i)) := by
  have hd' : divergesAt d ℓ1 ℓ2 := (divergesAt_symm d ℓ2 ℓ1).mp hd
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => h1 i, fun i hi => h2 i⟩
    have e2 : (∃ a, reqV (ℓ2, x2) (p a) i) ↔ ∃ a, reqV (ℓ1, x2) (p a) i :=
      exists_congr (fun a => reqV_shared_coord hd x2 (p a) i hi)
    exact (exists_req_max ℓ1 x1 x2 p i).mp ⟨h1 i, e2.mp (h2 i)⟩
  · rintro ⟨hlo, hhi1, hhi2⟩
    have h6 : d.val < 6 := d.isLt
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rcases lt_trichotomy i.val d.val with hi | hi | hi
      · exact ((exists_req_max ℓ1 x1 x2 p i).mpr (hlo i hi)).1
      · obtain ⟨a, ha⟩ := hhi2 ⟨6, by decide⟩ d.isLt
        have hi' : i = ⟨d.val, by omega⟩ := Fin.ext hi
        rw [hi']
        exact ⟨a, reqV_lca_of_leaf hd x1 x2 (p a) ha⟩
      · exact hhi1 i hi
    · rcases lt_trichotomy i.val d.val with hi | hi | hi
      · have e2 : (∃ a, reqV (ℓ2, x2) (p a) i) ↔ ∃ a, reqV (ℓ1, x2) (p a) i :=
          exists_congr (fun a => reqV_shared_coord hd x2 (p a) i hi)
        exact e2.mpr ((exists_req_max ℓ1 x1 x2 p i).mpr (hlo i hi)).2
      · obtain ⟨a, ha⟩ := hhi1 ⟨6, by decide⟩ d.isLt
        have hi' : i = ⟨d.val, by omega⟩ := Fin.ext hi
        rw [hi']
        exact ⟨a, reqV_lca_of_leaf hd' x2 x1 (p a) ha⟩
      · exact hhi2 i hi

/-- Disjoint tails: beyond the LCA, target 1's requirements are opened only inside its own
depth-`(d+1)` subtree. -/
theorem tail_side1 {d : Fin 6} {ℓ1 ℓ2 : Fin 64} (hd : divergesAt d ℓ2 ℓ1) (x : Fin 7 → ℕ)
    (y : Fin 64 × (Fin 7 → ℕ)) (i : Fin 7) (hi : d.val < i.val) (h : reqV (ℓ1, x) y i) :
    sharesPrefix (d.val + 1) y.1 ℓ1 := by
  unfold reqV at h
  by_cases hi6 : i.val < 6
  · simp only [hi6, ↓reduceDIte] at h
    rcases h with h | ⟨h1, _⟩
    · exact sharesPrefix_mono (j := i.val) (by omega) (by omega) h.1
    · exact sharesPrefix_mono (j := i.val + 1) (by omega) (by omega) h1
  · simp only [hi6, ↓reduceDIte] at h
    rw [h.1]; rfl

/-- The two depth-`(d+1)` subtrees of the LCA are disjoint. -/
theorem tail_disjoint {d : Fin 6} {ℓ1 ℓ2 : Fin 64} (hd : divergesAt d ℓ2 ℓ1) (y : Fin 64) :
    ¬ (sharesPrefix (d.val + 1) y ℓ1 ∧ sharesPrefix (d.val + 1) y ℓ2) := by
  rintro ⟨h1, h2⟩
  exact hd.2 (sharesPrefix_trans ((sharesPrefix_symm _ y ℓ2).mp h2) h1)

section JCount

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

/-- The split condition of `cov_pair_split_iff`. -/
def splitCond {ι : Type*} (d : ℕ) (ℓ1 ℓ2 : Fin 64) (x1 x2 : Fin 7 → ℕ) (p : ι → Fin 64 × (Fin 7 → ℕ)) : Prop :=
  (∀ i : Fin 7, i.val < d → ∃ a, reqV (ℓ1, vmax x1 x2) (p a) i) ∧
    (∀ i : Fin 7, d < i.val → ∃ a, reqV (ℓ1, x1) (p a) i) ∧
    (∀ i : Fin 7, d < i.val → ∃ a, reqV (ℓ2, x2) (p a) i)

instance {ι : Type*} [Fintype ι] (d : ℕ) (ℓ1 ℓ2 : Fin 64) (x1 x2 : Fin 7 → ℕ) (p : ι → Fin 64 × (Fin 7 → ℕ)) :
    Decidable (splitCond d ℓ1 ℓ2 x1 x2 p) := by unfold splitCond; infer_instance

/-- **`J` per-coordinate identity, count form.** -/
theorem locJ_eq_split (n : ℕ) {d : Fin 6} {ℓ1 ℓ2 : Fin 64} (hd : divergesAt d ℓ2 ℓ1) (v1 v2 : ℕ) :
    locJ dig n ℓ1 ℓ2 v1 v2 = ∑ e1 : C, ∑ e2 : C, ∑ p : Fin n → LR C,
      if hitL p ℓ1 = v1 ∧ hitL p ℓ2 = v2 ∧ splitCond d.val ℓ1 ℓ2 (dig e1) (dig e2) (digP dig p) then 1 else 0 := by
  unfold locJ
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e1 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e2 _
  apply Finset.sum_congr rfl; intro p _
  have h := cov_pair_split_iff hd (dig e1) (dig e2) (digP dig p)
  have h' : (covAll dig (ℓ1, e1) p ∧ covAll dig (ℓ2, e2) p) ↔ splitCond d.val ℓ1 ℓ2 (dig e1) (dig e2) (digP dig p) := h
  by_cases hh : hitL p ℓ1 = v1 ∧ hitL p ℓ2 = v2
  · by_cases hc : splitCond d.val ℓ1 ℓ2 (dig e1) (dig e2) (digP dig p)
    · rw [if_pos ⟨hh.1, hh.2, (h'.mpr hc).1, (h'.mpr hc).2⟩, if_pos ⟨hh.1, hh.2, hc⟩]
    · rw [if_neg (fun k => hc (h'.mp ⟨k.2.2.1, k.2.2.2⟩)), if_neg (fun k => hc k.2.2)]
  · rw [if_neg (fun k => hh ⟨k.1, k.2.1⟩), if_neg (fun k => hh ⟨k.1, k.2.1⟩)]

end JCount

end ShrincsGolfCandidate.RhoB2
