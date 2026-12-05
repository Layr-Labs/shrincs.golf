import ShrincsGolfCandidate.RhoB2.PairTree
import ShrincsGolfCandidate.RhoB2.PairLocal

/-!
# RHO-B2 · local cover identities on `Fin 32` (`Fin 6` digits) and mod-4 symmetry

1. **`f2` max identity**: `locf2 n ℓ v = ∑_{e1,e2} gcnt n ℓ v (vmax (dig e1) (dig e2))`.
2. **`J` per-coordinate max identity**: `locJ n ℓ1 ℓ2 v1 v2 = ∑ splitCond ...`.
3. **Mod-4 symmetry for missed insiders**: for any `a : ι` and any target leaves `(ℓ1, ℓ2)` with
   `ℓ1.val % 4 = ℓ2.val % 4` (`g = grp ℓ1.val`), `4 * #{ℓ ∉ {ℓ1, ℓ2} | P(ℓ) ∧ ℓ.val % 4 = g} ≤ #{ℓ ∉ {ℓ1, ℓ2} | P(ℓ)}`
   whenever `P` only accesses `ℓ` through `reqV (ℓ1, x1)` and `reqV (ℓ2, x2)`.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

/-! ### Digit-vector targets (`Fin 6` coordinates) -/

def vmax (x1 x2 : Fin 6 → ℕ) : Fin 6 → ℕ := fun i => max (x1 i) (x2 i)

def covV {ι : Type*} (t : Fin 32 × (Fin 6 → ℕ)) (p : ι → Fin 32 × (Fin 6 → ℕ)) : Prop :=
  ∀ i : Fin 6, ∃ a, reqV t (p a) i

theorem reqV_mono_digit (ℓ : Fin 32) (x x' : Fin 6 → ℕ) (y : Fin 32 × (Fin 6 → ℕ)) (i : Fin 6)
    (hx : x i ≤ x' i) (h : reqV (ℓ, x') y i) : reqV (ℓ, x) y i := by
  unfold reqV at h ⊢
  by_cases hi : i.val < 5
  · simp only [hi, ↓reduceDIte] at h ⊢
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, le_trans hx h2⟩
  · simp only [hi, ↓reduceDIte] at h ⊢
    exact ⟨h.1, le_trans hx h.2⟩

theorem exists_req_max {ι : Type*} (ℓ : Fin 32) (x1 x2 : Fin 6 → ℕ) (p : ι → Fin 32 × (Fin 6 → ℕ))
    (i : Fin 6) :
    ((∃ a, reqV (ℓ, x1) (p a) i) ∧ (∃ a, reqV (ℓ, x2) (p a) i)) ↔ ∃ a, reqV (ℓ, vmax x1 x2) (p a) i := by
  constructor
  · rintro ⟨⟨a1, h1⟩, ⟨a2, h2⟩⟩
    rcases le_total (x2 i) (x1 i) with h | h
    · refine ⟨a1, reqV_mono_digit ℓ (vmax x1 x2) x1 (p a1) i (by simp [vmax, h]) h1⟩
    · refine ⟨a2, reqV_mono_digit ℓ (vmax x1 x2) x2 (p a2) i (by simp [vmax, h]) h2⟩
  · rintro ⟨a, h⟩
    exact ⟨⟨a, reqV_mono_digit ℓ x1 (vmax x1 x2) (p a) i (le_max_left _ _) h⟩,
      ⟨a, reqV_mono_digit ℓ x2 (vmax x1 x2) (p a) i (le_max_right _ _) h⟩⟩

theorem cov_pair_same_leaf_iff {ι : Type*} (ℓ : Fin 32) (x1 x2 : Fin 6 → ℕ) (p : ι → Fin 32 × (Fin 6 → ℕ)) :
    (covV (ℓ, x1) p ∧ covV (ℓ, x2) p) ↔ covV (ℓ, vmax x1 x2) p := by
  unfold covV
  constructor
  · rintro ⟨h1, h2⟩ i; exact (exists_req_max ℓ x1 x2 p i).mp ⟨h1 i, h2 i⟩
  · intro h; exact ⟨fun i => ((exists_req_max ℓ x1 x2 p i).mpr (h i)).1,
      fun i => ((exists_req_max ℓ x1 x2 p i).mpr (h i)).2⟩

section Counts

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)

def digP {ι : Type*} (p : ι → LR C) : ι → Fin 32 × (Fin 6 → ℕ) := fun a => ((p a).1, dig (p a).2)

theorem covAll_iff_covV {ι : Type*} (t : LR C) (p : ι → LR C) :
    covAll dig t p ↔ covV (t.1, dig t.2) (digP dig p) := Iff.rfl

instance {ι : Type*} [Fintype ι] (t : Fin 32 × (Fin 6 → ℕ)) (p : ι → Fin 32 × (Fin 6 → ℕ)) :
    Decidable (covV t p) := by unfold covV; infer_instance

def gcnt (n : ℕ) (ℓ : Fin 32) (v : ℕ) (x : Fin 6 → ℕ) : ℕ :=
  ∑ p : Fin n → LR C, if hitL p ℓ = v ∧ covV (ℓ, x) (digP dig p) then 1 else 0

theorem locf_eq_g (n : ℕ) (ℓ : Fin 32) (v : ℕ) : locf dig n ℓ v = ∑ e : C, gcnt dig n ℓ v (dig e) := by
  unfold locf gcnt
  rw [Fintype.sum_prod_type]
  rfl

theorem locf2_eq_max (n : ℕ) (ℓ : Fin 32) (v : ℕ) :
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

/-! ### `J`: two leaves diverging at depth `d : Fin 5` -/

theorem sharesPrefix_iff_of_lca {d : Fin 5} {ℓ1 ℓ2 : Fin 32} (hd : divergesAt d ℓ2 ℓ1) (y : Fin 32)
    (j : ℕ) (hj : j ≤ d.val) : sharesPrefix j y ℓ1 ↔ sharesPrefix j y ℓ2 := by
  have h12 : sharesPrefix j ℓ2 ℓ1 := sharesPrefix_mono hj (by omega) hd.1
  constructor
  · intro h; exact sharesPrefix_trans h ((sharesPrefix_symm j ℓ2 ℓ1).mp h12)
  · intro h; exact sharesPrefix_trans h h12

theorem reqV_shared_coord {d : Fin 5} {ℓ1 ℓ2 : Fin 32} (hd : divergesAt d ℓ2 ℓ1) (x : Fin 6 → ℕ)
    (y : Fin 32 × (Fin 6 → ℕ)) (i : Fin 6) (hi : i.val < d.val) :
    reqV (ℓ2, x) y i ↔ reqV (ℓ1, x) y i := by
  have hi5 : i.val < 5 := by omega
  unfold reqV
  simp only [hi5, ↓reduceDIte]
  unfold divergesAt
  simp only
  rw [sharesPrefix_iff_of_lca hd y.1 i.val (by omega), sharesPrefix_iff_of_lca hd y.1 (i.val + 1) (by omega)]

theorem reqV_lca_of_leaf {d : Fin 5} {ℓ1 ℓ2 : Fin 32} (hd : divergesAt d ℓ2 ℓ1) (x x' : Fin 6 → ℕ)
    (y : Fin 32 × (Fin 6 → ℕ)) (h : reqV (ℓ2, x') y ⟨5, by decide⟩) : reqV (ℓ1, x) y ⟨d.val, by omega⟩ := by
  unfold reqV at h ⊢
  simp only [lt_self_iff_false, ↓reduceDIte] at h
  simp only [d.isLt, ↓reduceDIte]
  left
  rw [h.1]; exact hd

theorem cov_pair_split_iff {ι : Type*} {d : Fin 5} {ℓ1 ℓ2 : Fin 32} (hd : divergesAt d ℓ2 ℓ1)
    (x1 x2 : Fin 6 → ℕ) (p : ι → Fin 32 × (Fin 6 → ℕ)) :
    (covV (ℓ1, x1) p ∧ covV (ℓ2, x2) p) ↔
      ((∀ i : Fin 6, i.val < d.val → ∃ a, reqV (ℓ1, vmax x1 x2) (p a) i) ∧
        (∀ i : Fin 6, d.val < i.val → ∃ a, reqV (ℓ1, x1) (p a) i) ∧
        (∀ i : Fin 6, d.val < i.val → ∃ a, reqV (ℓ2, x2) (p a) i)) := by
  have hd' : divergesAt d ℓ1 ℓ2 := (divergesAt_symm d ℓ2 ℓ1).mp hd
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => h1 i, fun i hi => h2 i⟩
    have e2 : (∃ a, reqV (ℓ2, x2) (p a) i) ↔ ∃ a, reqV (ℓ1, x2) (p a) i :=
      exists_congr (fun a => reqV_shared_coord hd x2 (p a) i hi)
    exact (exists_req_max ℓ1 x1 x2 p i).mp ⟨h1 i, e2.mp (h2 i)⟩
  · rintro ⟨hlo, hhi1, hhi2⟩
    have h5 : d.val < 5 := d.isLt
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rcases lt_trichotomy i.val d.val with hi | hi | hi
      · exact ((exists_req_max ℓ1 x1 x2 p i).mpr (hlo i hi)).1
      · obtain ⟨a, ha⟩ := hhi2 ⟨5, by decide⟩ d.isLt
        have hi' : i = ⟨d.val, by omega⟩ := Fin.ext hi
        rw [hi']
        exact ⟨a, reqV_lca_of_leaf hd x1 x2 (p a) ha⟩
      · exact hhi1 i hi
    · rcases lt_trichotomy i.val d.val with hi | hi | hi
      · have e2 : (∃ a, reqV (ℓ2, x2) (p a) i) ↔ ∃ a, reqV (ℓ1, x2) (p a) i :=
          exists_congr (fun a => reqV_shared_coord hd x2 (p a) i hi)
        exact e2.mpr ((exists_req_max ℓ1 x1 x2 p i).mpr (hlo i hi)).2
      · obtain ⟨a, ha⟩ := hhi1 ⟨5, by decide⟩ d.isLt
        have hi' : i = ⟨d.val, by omega⟩ := Fin.ext hi
        rw [hi']
        exact ⟨a, reqV_lca_of_leaf hd' x2 x1 (p a) ha⟩
      · exact hhi2 i hi

theorem tail_side1 {d : Fin 5} {ℓ1 ℓ2 : Fin 32} (_hd : divergesAt d ℓ2 ℓ1) (x : Fin 6 → ℕ)
    (y : Fin 32 × (Fin 6 → ℕ)) (i : Fin 6) (hi : d.val < i.val) (h : reqV (ℓ1, x) y i) :
    sharesPrefix (d.val + 1) y.1 ℓ1 := by
  unfold reqV at h
  by_cases hi5 : i.val < 5
  · simp only [hi5, ↓reduceDIte] at h
    rcases h with h | ⟨h1, _⟩
    · exact sharesPrefix_mono (j := i.val) (by omega) (by omega) h.1
    · exact sharesPrefix_mono (j := i.val + 1) (by omega) (by omega) h1
  · simp only [hi5, ↓reduceDIte] at h
    rw [h.1]; rfl

theorem tail_disjoint {d : Fin 5} {ℓ1 ℓ2 : Fin 32} (hd : divergesAt d ℓ2 ℓ1) (y : Fin 32) :
    ¬ (sharesPrefix (d.val + 1) y ℓ1 ∧ sharesPrefix (d.val + 1) y ℓ2) := by
  rintro ⟨h1, h2⟩
  exact hd.2 (sharesPrefix_trans ((sharesPrefix_symm _ y ℓ2).mp h2) h1)

section JCount

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)

def splitCond {ι : Type*} (d : ℕ) (ℓ1 ℓ2 : Fin 32) (x1 x2 : Fin 6 → ℕ) (p : ι → Fin 32 × (Fin 6 → ℕ)) : Prop :=
  (∀ i : Fin 6, i.val < d → ∃ a, reqV (ℓ1, vmax x1 x2) (p a) i) ∧
    (∀ i : Fin 6, d < i.val → ∃ a, reqV (ℓ1, x1) (p a) i) ∧
    (∀ i : Fin 6, d < i.val → ∃ a, reqV (ℓ2, x2) (p a) i)

instance {ι : Type*} [Fintype ι] (d : ℕ) (ℓ1 ℓ2 : Fin 32) (x1 x2 : Fin 6 → ℕ) (p : ι → Fin 32 × (Fin 6 → ℕ)) :
    Decidable (splitCond d ℓ1 ℓ2 x1 x2 p) := by unfold splitCond; infer_instance

theorem locJ_eq_split (n : ℕ) {d : Fin 5} {ℓ1 ℓ2 : Fin 32} (hd : divergesAt d ℓ2 ℓ1) (v1 v2 : ℕ) :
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

/-! ### Mod-4 symmetry for missed insiders entering `Vs` or `Vts` -/

theorem reqV_xor_low2 (x : Fin 6 → ℕ) (ℓ ℓa : Fin 32) (c : Fin 6 → ℕ) (hn : ¬ sharesPrefix 3 ℓa ℓ)
    (k : Fin 4) (i : Fin 6) :
    reqV (ℓ, x) (⟨ℓa.val ^^^ k.val, Nat.xor_lt_two_pow (n := 5) ℓa.isLt (by omega)⟩, c) i ↔
      reqV (ℓ, x) (ℓa, c) i := by
  unfold reqV
  by_cases hi : i.val < 5
  · simp only [hi, ↓reduceDIte]
    rw [divergesAt_xor_low2 hn k ⟨i.val, hi⟩, sharesPrefix_xor_low2 hn k (i.val + 1) (by omega)]
  · simp only [hi, ↓reduceDIte]
    have hne1 : ℓa ≠ ℓ := fun h => hn (by subst h; rfl)
    have hne2 : (⟨ℓa.val ^^^ k.val, Nat.xor_lt_two_pow (n := 5) ℓa.isLt (by omega)⟩ : Fin 32) ≠ ℓ := by
      intro h; apply hn
      exact (sharesPrefix_xor_low2 hn k 3 (by omega)).mp (by rw [h]; rfl)
    simp [hne1, hne2]

/-- If `ℓ1.val % 4 = g` and `T ⊆ Fin 32 \ {ℓ1, ℓ2}` (`ℓ2.val % 4 = g` when present) is closed under
low-2-bit XOR outside `ℓ1`'s and `ℓ2`'s depth-3 blocks, then at most `1/4` of `T` has `% 4 = g`. -/
theorem mod4_quarter_of_low2_closed (g : Fin 4) (S : Finset (Fin 32))
    (ℓ1 ℓ2 : Fin 32) (h1 : ℓ1.val % 4 = g.val) (h2 : ℓ2.val % 4 = g.val)
    (hmiss1 : ℓ1 ∉ S) (hmiss2 : ℓ2 ∉ S)
    (hclosed : ∀ ℓ ∈ S, ¬ sharesPrefix 3 ℓ ℓ1 → ¬ sharesPrefix 3 ℓ ℓ2 →
      ∀ k : Fin 4, ⟨ℓ.val ^^^ k.val, Nat.xor_lt_two_pow (n := 5) ℓ.isLt (by omega)⟩ ∈ S) :
    4 * (S.filter fun ℓ : Fin 32 => ℓ.val % 4 = g.val).card ≤ S.card := by
  -- Partition `Fin 32` into its 8 depth-3 blocks `{ℓ | ℓ.val / 4 = b}` (`b : Fin 8`).
  have hpart : ∀ b : Fin 8,
      4 * ((S.filter fun ℓ : Fin 32 => ℓ.val / 4 = b.val).filter fun ℓ => ℓ.val % 4 = g.val).card ≤
        (S.filter fun ℓ : Fin 32 => ℓ.val / 4 = b.val).card := by
    intro b
    let B := S.filter fun ℓ : Fin 32 => ℓ.val / 4 = b.val
    by_cases hb1 : b.val = ℓ1.val / 4
    · have hz : (B.filter fun ℓ : Fin 32 => ℓ.val % 4 = g.val).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ℓ hℓ hg
        rw [Finset.mem_filter] at hℓ
        have hdiv : ℓ.val / 4 = ℓ1.val / 4 := hℓ.2.trans hb1
        have hmod : ℓ.val % 4 = ℓ1.val % 4 := hg.trans h1.symm
        have heq : ℓ = ℓ1 := Fin.ext (by omega)
        exact hmiss1 (heq ▸ hℓ.1)
      rw [hz]; omega
    · by_cases hb2 : b.val = ℓ2.val / 4
      · have hz : (B.filter fun ℓ : Fin 32 => ℓ.val % 4 = g.val).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ℓ hℓ hg
          rw [Finset.mem_filter] at hℓ
          have hdiv : ℓ.val / 4 = ℓ2.val / 4 := hℓ.2.trans hb2
          have hmod : ℓ.val % 4 = ℓ2.val % 4 := hg.trans h2.symm
          have heq : ℓ = ℓ2 := Fin.ext (by omega)
          exact hmiss2 (heq ▸ hℓ.1)
        rw [hz]; omega
      · -- Neither block contains ℓ1 nor ℓ2: either B is empty or B is all 4 elements of block b!
        change 4 * (B.filter fun ℓ : Fin 32 => ℓ.val % 4 = g.val).card ≤ B.card
        rcases B.eq_empty_or_nonempty with hbe | ⟨ℓ0, hℓ0⟩
        · rw [hbe]; simp
        · rw [Finset.mem_filter] at hℓ0
          have hn1 : ¬ sharesPrefix 3 ℓ0 ℓ1 := by
            unfold sharesPrefix; rw [show 5 - 3 = 2 by decide]; intro h; apply hb1
            have := hℓ0.2; omega
          have hn2 : ¬ sharesPrefix 3 ℓ0 ℓ2 := by
            unfold sharesPrefix; rw [show 5 - 3 = 2 by decide]; intro h; apply hb2
            have := hℓ0.2; omega
          have hsub : Finset.univ.filter (fun ℓ : Fin 32 => ℓ.val / 4 = b.val) ⊆ B := by
            intro ℓ hℓ
            rw [Finset.mem_filter] at hℓ
            have hxor : ℓ.val / 4 = ℓ0.val / 4 := hℓ.2.trans hℓ0.2.symm
            let k : Fin 4 := ⟨(ℓ.val ^^^ ℓ0.val) % 4, Nat.mod_lt _ (by decide)⟩
            have hkeq : ℓ = ⟨ℓ0.val ^^^ k.val, Nat.xor_lt_two_pow (n := 5) ℓ0.isLt (by omega)⟩ := by
              have hval : ℓ.val = ℓ0.val ^^^ ((ℓ.val ^^^ ℓ0.val) % 4) :=
                (by decide : ∀ (a b : Fin 32), a.val / 4 = b.val / 4 →
                  a.val = b.val ^^^ ((a.val ^^^ b.val) % 4)) ℓ ℓ0 hxor
              exact Fin.ext hval
            rw [Finset.mem_filter]
            exact ⟨hkeq ▸ hclosed ℓ0 hℓ0.1 hn1 hn2 k, hℓ.2⟩
          have hBeq : B = Finset.univ.filter (fun ℓ : Fin 32 => ℓ.val / 4 = b.val) :=
            Finset.Subset.antisymm (Finset.filter_subset_filter _ (Finset.subset_univ _)) hsub
          rw [hBeq]
          clear hsub hBeq hclosed hb1 hb2 hℓ0 hn1 hn2 B hmiss1 hmiss2 h1 h2 ℓ1 ℓ2 S
          revert b g; decide
  have hsumL : (S.filter fun ℓ : Fin 32 => ℓ.val % 4 = g.val).card =
      ∑ b : Fin 8, ((S.filter fun ℓ : Fin 32 => ℓ.val / 4 = b.val).filter fun ℓ => ℓ.val % 4 = g.val).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ℓ; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hS, hg⟩; exact ⟨⟨ℓ.val / 4, by omega⟩, ⟨⟨hS, rfl⟩, hg⟩⟩
      · rintro ⟨_, ⟨⟨hS, _⟩, hg⟩⟩; exact ⟨hS, hg⟩
    · intro b1 _ b2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ℓ h1' h2'
      simp only [Finset.mem_filter] at h1' h2'; exact hne (Fin.ext (h1'.1.2.symm.trans h2'.1.2))
  have hsumR : S.card = ∑ b : Fin 8, (S.filter fun ℓ : Fin 32 => ℓ.val / 4 = b.val).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ℓ; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · intro hS; exact ⟨⟨ℓ.val / 4, by omega⟩, hS, rfl⟩
      · rintro ⟨_, hS, _⟩; exact hS
    · intro b1 _ b2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ℓ h1' h2'
      simp only [Finset.mem_filter] at h1' h2'; exact hne (Fin.ext (h1'.2.symm.trans h2'.2))
  rw [hsumL, hsumR, Finset.mul_sum]
  exact Finset.sum_le_sum (fun b _ => hpart b)

end ShrincsGolfCandidate.RhoB2
