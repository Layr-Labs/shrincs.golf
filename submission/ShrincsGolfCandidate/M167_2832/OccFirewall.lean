import ShrincsGolfCandidate.M167_2832.OccOwner
import ShrincsGolfCandidate.M167_2832.OccSummary160

/-!
# `M167_2832` 100%-Disjoint Per-`r_max` Firewall & Deterministic 6-Pair `B6` Bound (`OccFirewall.lean`)

Proves:
1. Rational uniform expectation `umean` helpers.
2. Backward-inductive owner knowledge `Known H r ow` (guardless `L = 4` at `r = 0..10`,
   Mode 3 `L = 2` guarded + `lgt` at `r = 11`).
3. Physical coverage predicate `bgsCovered H t` (monotone in `H`), direct-range coverage
   `ForgeDirectFrom H t r0`, and prefix coverage `ForgePrefixDirect H t k`.
4. 100%-disjoint per-`r_max` firewall partition `bgsCovered_partition_disjoint` across `r_max = 1..10`,
   with cascade event `CascAt H s` conditioned on `(leaves0 (s-1), leaves0 s)`.
5. Exact conditional cascade probability bound `umean_cascAt_le_pCascUb` and `PS` probability bound
   `umean_PS_le_p16Ub`.
6. Deterministic 6-pair odd-round owner bound `umean_forgeDirect0_le_B6` for EVERY fixed `H`,
   giving `m2 ≤ M2_B6_256 / 2^256` with zero `PairDP` / `RhoB2` tables!
-/

namespace ShrincsGolfCandidate.M167_2832.OccFirewall

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocalData0 (UNIT)
open ShrincsGolfCandidate.M167_2832.OccDP (binom16Q Q_CUT)
open ShrincsGolfCandidate.M167_2832.OccSummary160
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

/-! ### 1. Rational Uniform Expectation `umean` -/

noncomputable def umean (A : Type*) [Fintype A] (f : A → ℚ) : ℚ :=
  (∑ a : A, f a) / (Fintype.card A : ℚ)

theorem umean_const (A : Type*) [Fintype A] [Nonempty A] (c : ℚ) :
    umean A (fun _ => c) = c := by
  unfold umean
  have hc : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hc]

theorem umean_mono {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a ≤ g a) :
    umean A f ≤ umean A g := by
  unfold umean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem umean_nonneg {A : Type*} [Fintype A] {f : A → ℚ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ umean A f := by
  unfold umean
  exact div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem umean_congr {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a = g a) :
    umean A f = umean A g := by
  unfold umean; congr 1; exact Finset.sum_congr rfl fun a _ => h a

theorem umean_add {A : Type*} [Fintype A] (f g : A → ℚ) :
    umean A (fun a => f a + g a) = umean A f + umean A g := by
  unfold umean; rw [Finset.sum_add_distrib, add_div]

theorem umean_mul_left {A : Type*} [Fintype A] (c : ℚ) (f : A → ℚ) :
    umean A (fun a => c * f a) = c * umean A f := by
  unfold umean; rw [← Finset.mul_sum, mul_div_assoc]

theorem umean_mul_right {A : Type*} [Fintype A] (f : A → ℚ) (c : ℚ) :
    umean A (fun a => f a * c) = umean A f * c := by
  unfold umean; rw [← Finset.sum_mul, div_mul_eq_mul_div]

theorem umean_sum {A J : Type*} [Fintype A] (s : Finset J) (f : J → A → ℚ) :
    umean A (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, umean A (f j) := by
  unfold umean; rw [Finset.sum_comm, Finset.sum_div]

theorem umean_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℚ) :
    umean (A × B) f = umean A (fun a => umean B (fun b => f (a, b))) := by
  unfold umean
  simp only [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (Fintype.card B : ℚ)]
  rw [Fintype.sum_prod_type]

theorem umean_prod_mul {A B : Type*} [Fintype A] [Fintype B] (f : A → ℚ) (g : B → ℚ) :
    umean (A × B) (fun p => f p.1 * g p.2) = umean A f * umean B g := by
  rw [umean_prod]
  simp_rw [umean_mul_left, umean_mul_right]

theorem umean_prod_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℚ) :
    umean (A × B) (fun p => f p.1) = umean A f := by
  rw [umean_prod]
  exact umean_congr fun a => umean_const B (f a)

theorem umean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℚ) :
    umean A (fun a => f (e a)) = umean B f := by
  unfold umean
  rw [Fintype.card_congr e, Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)]

theorem umean_le_one_of_ind {A : Type*} [Fintype A] [Nonempty A] (P : A → Prop) [DecidablePred P] :
    umean A (fun a => if P a then (1 : ℚ) else 0) ≤ 1 := by
  calc umean A (fun a => if P a then (1 : ℚ) else 0)
      ≤ umean A (fun _ => (1 : ℚ)) := umean_mono fun a => by split_ifs <;> norm_num
    _ = 1 := umean_const A 1

/-! ### 1b. Rank-Field Types of `BgsChoice` (Rank Tapes)

The Occ tapes hold the HMsg ranks themselves, not codewords. Under the weighted codeword law
(`wordOfRank` with multiplicities) the rank-to-codeword map is not a bijection, so the tapes,
the `B6` split below and the `OccComplete` coordinate splits are all stated on the rank fields.
These names read the rank types off `BgsChoice` itself, so nothing here restates a radix. -/

/-- Codomain of a function type (names the type of a `BgsChoice` field without restating it). -/
abbrev fieldTy {α β : Type} (_ : α → β) : Type := β

/-- Type of the round-0 rank field `BgsChoice.rk0`. -/
abbrev BgsRank0 : Type := fieldTy BgsChoice.rk0

/-- Type of a middle-round rank field `BgsChoice.rkM k` (`k : Fin 10`). -/
abbrev BgsRankM : Type := fieldTy fun b : BgsChoice => b.rkM 0

/-- Type of the terminal round-11 rank field `BgsChoice.rk11`. -/
abbrev BgsRankL : Type := fieldTy BgsChoice.rk11

/-! ### 2. Backward-Inductive Owner Knowledge `Known` & Physical Coverage `bgsCovered` -/

/-- Backward-inductive owner knowledge from round `11` down to round `0`. -/
def KnownRev {I : Type*} (H : I → BgsChoice) : Nat → Owner → Prop
  | 0, ow => ∃ i : I, bgsOwner (H i) ⟨11, by decide⟩ = ow
  | k + 1, ow =>
    if hlt : k + 1 ≤ 11 then
      (∃ i : I, bgsOwner (H i) ⟨11 - (k + 1), by unfold BGS_ROUNDS; omega⟩ = ow) ∨
      (∀ y : Nibble, KnownRev H k (ow.shift y))
    else False

def Known {I : Type*} (H : I → BgsChoice) (r : Rounds) (ow : Owner) : Prop :=
  KnownRev H (11 - r.val) ow

theorem known_11 {I : Type*} (H : I → BgsChoice) (ow : Owner) :
    Known H ⟨11, by decide⟩ ow ↔ ∃ i : I, bgsOwner (H i) ⟨11, by decide⟩ = ow :=
  Iff.rfl

theorem known_step {I : Type*} (H : I → BgsChoice) (r : Fin 11) (ow : Owner) :
    Known H ⟨r.val, by unfold BGS_ROUNDS; omega⟩ ow ↔
      (∃ i : I, bgsOwner (H i) ⟨r.val, by unfold BGS_ROUNDS; omega⟩ = ow) ∨
      (∀ y : Nibble, Known H ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩ (ow.shift y)) := by
  unfold Known
  have hsub : 11 - r.val = (11 - (r.val + 1)) + 1 := by omega
  have hle11 : (11 - (r.val + 1)) + 1 ≤ 11 := by omega
  have hback : 11 - ((11 - (r.val + 1)) + 1) = r.val := by omega
  rw [hsub]
  simp only [KnownRev, hle11, ↓reduceDIte, hback]

theorem known_mono {I J : Type*} {H₁ : I → BgsChoice} {H₂ : J → BgsChoice}
    (hsub : ∀ i : I, ∃ j : J, H₁ i = H₂ j) :
    ∀ (r : Rounds) (ow : Owner), Known H₁ r ow → Known H₂ r ow := by
  suffices ∀ (k : Nat) (ow : Owner), KnownRev H₁ k ow → KnownRev H₂ k ow by
    intro r ow h; exact this (11 - r.val) ow h
  intro k
  induction k with
  | zero =>
    rintro ow ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hsub i
    exact ⟨j, hj ▸ hi⟩
  | succ k ih =>
    intro ow h
    unfold KnownRev at h ⊢
    by_cases hle : k + 1 ≤ 11
    · rw [dif_pos hle] at h ⊢
      rcases h with ⟨i, hi⟩ | hall
      · obtain ⟨j, hj⟩ := hsub i; exact Or.inl ⟨j, hj ▸ hi⟩
      · exact Or.inr fun y => ih (ow.shift y) (hall y)
    · rw [dif_neg hle] at h; exact h.elim

/-- Round-11 Mode 3 `L = 2` guarded + `lgt` coverage. -/
def covered11 {I : Type*} (H : I → BgsChoice) (t : BgsChoice) : Prop :=
  ∀ j : Fin 3, ∃ i : I,
    bgsOwner (H i) ⟨11, by decide⟩ = bgsOwner t ⟨11, by decide⟩ ∧
    priorMeetsLGT t.leaf11 (bgsWordL t) (H i).leaf11 (bgsWordL (H i)) j

/-- Guardless `L = 4` round-`r` physical coverage (`r ∈ 0..10`), allowing bottom-up reconstruction
    via `Known H (r + 1)`. -/
def coveredGL {I : Type*} (H : I → BgsChoice) (t : BgsChoice) (r : Fin 11) : Prop :=
  ∀ d : Fin 4,
    (∃ i : I, bgsOwner (H i) ⟨r.val, by unfold BGS_ROUNDS; omega⟩ =
        bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩ ∧
      priorMeetsGL (t.leaves0 r) (bgsWordGL t r) ((H i).leaves0 r) (bgsWordGL (H i) r) d) ∨
    (∀ x : Nibble, inSibBlock d (t.leaves0 r) x →
      Known H ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩
        ((bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩).shift x))

/-- Guardless `L = 4` round-`r` direct coverage (Model E: only directly hit child owners at `r + 1`). -/
def coveredGLDirect {I : Type*} (H : I → BgsChoice) (t : BgsChoice) (r : Fin 11) : Prop :=
  ∀ d : Fin 4,
    (∃ i : I, bgsOwner (H i) ⟨r.val, by unfold BGS_ROUNDS; omega⟩ =
        bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩ ∧
      priorMeetsGL (t.leaves0 r) (bgsWordGL t r) ((H i).leaves0 r) (bgsWordGL (H i) r) d) ∨
    (∀ x : Nibble, inSibBlock d (t.leaves0 r) x →
      ∃ i : I, bgsOwner (H i) ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩ =
        (bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩).shift x)

/-- Complete physical BGS coverage predicate for `M167_2832`. -/
def bgsCovered {I : Type*} (H : I → BgsChoice) (t : BgsChoice) : Prop :=
  (∀ r : Fin 11, coveredGL H t r) ∧ covered11 H t

/-- Direct coverage on suffix rounds `r0..11`. -/
def ForgeDirectFrom {I : Type*} (H : I → BgsChoice) (t : BgsChoice) (r0 : Nat) : Prop :=
  (∀ r : Fin 11, r0 ≤ r.val → coveredGLDirect H t r) ∧ covered11 H t

/-- Direct coverage on prefix rounds `0..k` (`k ≤ 10`). -/
def ForgePrefixDirect {I : Type*} (H : I → BgsChoice) (t : BgsChoice) (k : Nat) : Prop :=
  ∀ r : Fin 11, r.val ≤ k → coveredGLDirect H t r

theorem bgsCovered_mono {I J : Type*} {H₁ : I → BgsChoice} {H₂ : J → BgsChoice}
    (hsub : ∀ i : I, ∃ j : J, H₁ i = H₂ j) {t : BgsChoice} :
    bgsCovered H₁ t → bgsCovered H₂ t := by
  rintro ⟨hgl, h11⟩
  refine ⟨fun r d => ?_, fun j => ?_⟩
  · rcases hgl r d with ⟨i, h1, h2⟩ | hall
    · obtain ⟨j, hj⟩ := hsub i; exact Or.inl ⟨j, hj ▸ h1, hj ▸ h2⟩
    · exact Or.inr fun x hx => known_mono hsub _ _ (hall x hx)
  · obtain ⟨i, h1, h2⟩ := h11 j
    obtain ⟨j', hj'⟩ := hsub i
    exact ⟨j', hj' ▸ h1, hj' ▸ h2⟩

theorem not_bgsCovered_empty (t : BgsChoice) : ¬ bgsCovered (Fin.elim0 : Fin 0 → BgsChoice) t := by
  rintro ⟨_, h11⟩
  obtain ⟨i, _⟩ := h11 ⟨0, by decide⟩
  exact i.elim0

/-! ### 3. 100%-Disjoint Per-`r_max` Firewall Partition -/

def PairSurj {I : Type*} (a b : I → Nibble) : Prop :=
  ∃ x : Nibble, ∀ y : Nibble, ∃ i : I, a i = x ∧ b i = y

/-- Pair surjection at `s ∈ 1..10` (`s = idx + 1` for `idx : Fin 10`), depending ONLY on
    `leaves0 (s - 1)` and `leaves0 s`. -/
def PS {I : Type*} (H : I → BgsChoice) (s : Fin 10) : Prop :=
  PairSurj (fun i => (H i).leaves0 ⟨s.val, by omega⟩)
           (fun i => (H i).leaves0 ⟨s.val + 1, by omega⟩)

/-- Any pair surjection across rounds `1..10`. -/
def BU {I : Type*} (H : I → BgsChoice) : Prop :=
  ∃ s : Fin 10, PS H s

/-- Backward induction: if no `PS H s` occurs for `s.val + 1 ≥ r_start` (i.e. `r_start - 1 ≤ s.val`),
    then `Known H r` is purely direct for all `r ≥ r_start`. -/
theorem known_exact_from {I : Type*} {H : I → BgsChoice} {r_start : Nat} (hr1 : 1 ≤ r_start)
    (hno : ∀ s : Fin 10, r_start ≤ s.val + 1 → ¬ PS H s) :
    ∀ (r : Rounds), r_start ≤ r.val → ∀ ow : Owner,
      Known H r ow ↔ ∃ i : I, bgsOwner (H i) r = ow := by
  suffices ∀ (k : Nat), r_start + k ≤ 11 → ∀ ow : Owner,
      Known H ⟨11 - k, by unfold BGS_ROUNDS; omega⟩ ow ↔
        ∃ i : I, bgsOwner (H i) ⟨11 - k, by unfold BGS_ROUNDS; omega⟩ = ow by
    intro r hr ow
    have hr12 : r.val < 12 := r.isLt
    have hEq : (⟨11 - (11 - r.val), by unfold BGS_ROUNDS; omega⟩ : Rounds) = r :=
      Fin.ext (by dsimp only; omega)
    simpa only [hEq] using this (11 - r.val) (by omega) ow
  intro k
  induction k with
  | zero => intro _ ow; exact known_11 H ow
  | succ k ih =>
    intro hk ow
    have hlt : 11 - (k + 1) < 11 := by omega
    rw [known_step H ⟨11 - (k + 1), hlt⟩ ow]
    constructor
    · rintro (hdir | hall)
      · exact hdir
      · exfalso
        let s : Fin 10 := ⟨10 - (k + 1), by omega⟩
        apply hno s (by dsimp only [s]; omega)
        refine ⟨ow.recent, fun y => ?_⟩
        have hy := (ih (by omega) (ow.shift y)).mp (by
          have heq : (⟨11 - (k + 1) + 1, by unfold BGS_ROUNDS; omega⟩ : Rounds) =
              ⟨11 - k, by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp only; omega)
          simpa only [heq] using hall y)
        obtain ⟨i, hi⟩ := hy
        refine ⟨i, ?_⟩
        have heq2 : (⟨11 - k, by unfold BGS_ROUNDS; omega⟩ : Rounds) =
            ⟨s.val + 2, by unfold BGS_ROUNDS; dsimp only [s]; omega⟩ :=
          Fin.ext (by dsimp only [s]; omega)
        rw [heq2, bgsOwner_succ_eq_shift (H i) s ow y] at hi
        exact hi
    · intro hdir; exact Or.inl hdir

section FiniteCascade
variable {q : Nat}

/-- The set of nibbles `y : Nibble` completely saturated by `(leaves0 s, leaves0 (s + 1))`.
    Depends ONLY on coordinates `s` and `s + 1` of `H`. -/
noncomputable def satSet (H : Fin q → BgsChoice) (s : Fin 10) : Finset Nibble := by
  classical
  exact Finset.univ.filter fun y =>
    ∀ z : Nibble, ∃ i : Fin q,
      (H i).leaves0 ⟨s.val, by omega⟩ = y ∧ (H i).leaves0 ⟨s.val + 1, by omega⟩ = z

/-- Cascade event at `s : Fin 10` (`s.val ≥ 1`, i.e., `r_max = s.val + 1 ≥ 2`):
    among the remaining queries `i` with `leaves0 s ∉ satSet H s`, some nibble `x` is hit at least
    `16 - (satSet H s).card` times in coordinate `leaves0 (s - 1)`. -/
noncomputable def CascAt (H : Fin q → BgsChoice) (s : Fin 10) (hs : 1 ≤ s.val) : Prop := by
  classical
  exact ∃ x : Nibble,
    16 - (satSet H s).card ≤
      (Finset.univ.filter fun i : Fin q =>
        (H i).leaves0 ⟨s.val, by omega⟩ ∉ satSet H s ∧
        (H i).leaves0 ⟨s.val - 1, by omega⟩ = x).card

/-- Each saturated nibble in `satSet H s` consumes at least 16 distinct queries `i : Fin q`. -/
theorem satSet_card_mul16_le (H : Fin q → BgsChoice) (s : Fin 10) :
    16 * (satSet H s).card ≤
      (Finset.univ.filter fun i : Fin q => (H i).leaves0 ⟨s.val, by omega⟩ ∈ satSet H s).card := by
  classical
  have hpart : (Finset.univ.filter fun i : Fin q => (H i).leaves0 ⟨s.val, by omega⟩ ∈ satSet H s) =
      (satSet H s).biUnion (fun y => Finset.univ.filter fun i : Fin q => (H i).leaves0 ⟨s.val, by omega⟩ = y) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]; exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hy, heq⟩ => heq ▸ hy⟩
  rw [hpart, Finset.card_biUnion]
  · calc 16 * (satSet H s).card = ∑ _y ∈ satSet H s, 16 := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ satSet H s, (Finset.univ.filter fun i : Fin q => (H i).leaves0 ⟨s.val, by omega⟩ = y).card := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hsat : ∀ z : Nibble, ∃ i : Fin q,
              (H i).leaves0 ⟨s.val, by omega⟩ = y ∧ (H i).leaves0 ⟨s.val + 1, by omega⟩ = z :=
            (Finset.mem_filter.mp hy).2
          let pick : Nibble → {i : Fin q // (H i).leaves0 ⟨s.val, by omega⟩ = y} := fun z =>
            ⟨Classical.choose (hsat z), (Classical.choose_spec (hsat z)).1⟩
          have hinj : Function.Injective pick := fun z₁ z₂ heq => by
            have h1 := (Classical.choose_spec (hsat z₁)).2
            have h2 := (Classical.choose_spec (hsat z₂)).2
            have hc : Classical.choose (hsat z₁) = Classical.choose (hsat z₂) := congrArg Subtype.val heq
            rw [hc] at h1; exact h1.symm.trans h2
          have hle := Fintype.card_le_of_injective pick hinj
          rw [Fintype.card_fin, Fintype.card_subtype] at hle
          exact hle
  · intro y₁ _ y₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- If `s` is the largest index with `PS H s` (`s.val ≥ 1`), and `¬ CascAt H s`, then
    `Known H s` (round `s.val` = `r_max - 1`) is purely direct! -/
theorem known_below_rmax_exact {H : Fin q → BgsChoice} (s : Fin 10) (hs : 1 ≤ s.val)
    (hmax : ∀ s' : Fin 10, s.val < s'.val → ¬ PS H s')
    (hncasc : ¬ CascAt H s hs) (ow : Owner) :
    Known H ⟨s.val, by unfold BGS_ROUNDS; omega⟩ ow ↔
      ∃ i : Fin q, bgsOwner (H i) ⟨s.val, by unfold BGS_ROUNDS; omega⟩ = ow := by
  have hex_above := known_exact_from (H := H) (r_start := s.val + 2) (by omega)
    (fun s' hs' => hmax s' (by omega))
  rw [known_step H ⟨s.val, by omega⟩ ow]
  constructor
  · rintro (hdir | hall)
    · exact hdir
    · exfalso; apply hncasc
      refine ⟨ow.recent, ?_⟩
      -- Every `y ∉ satSet H s` yields a distinct `i` with `leaves0 s = y` and `leaves0 (s-1) = ow.recent`!
      have hy_hit : ∀ y : Nibble, y ∉ satSet H s →
          ∃ i : Fin q, (H i).leaves0 ⟨s.val, by omega⟩ = y ∧
            (H i).leaves0 ⟨s.val - 1, by omega⟩ = ow.recent := by
        intro y hny
        have hky := hall y
        rw [known_step H ⟨s.val + 1, by omega⟩ (ow.shift y)] at hky
        rcases hky with ⟨i, hi⟩ | hall2
        · refine ⟨i, ?_⟩
          have heq : (⟨s.val + 1, by unfold BGS_ROUNDS; omega⟩ : Rounds) =
              ⟨(s.val - 1) + 2, by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, bgsOwner_succ_eq_shift (H i) ⟨s.val - 1, by omega⟩ ow y] at hi
          have he2 : (⟨s.val - 1 + 1, by omega⟩ : Fin 11) = ⟨s.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [he2] at hi
          exact ⟨hi.2, hi.1⟩
        · exfalso; apply hny
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z => ?_⟩
          have hz := (hex_above ⟨s.val + 2, by unfold BGS_ROUNDS; omega⟩ (by dsimp only; omega)
            ((ow.shift y).shift z)).mp (hall2 z)
          obtain ⟨i, hi⟩ := hz
          rw [bgsOwner_succ_eq_shift (H i) s (ow.shift y) z] at hi
          exact ⟨i, hi⟩
      let Scomp : Finset Nibble := Finset.univ \ satSet H s
      have hcard_c : Scomp.card = 16 - (satSet H s).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      rw [← hcard_c]
      let f : {y : Nibble // y ∈ Scomp} →
          {i : Fin q // (H i).leaves0 ⟨s.val, by omega⟩ ∉ satSet H s ∧
                        (H i).leaves0 ⟨s.val - 1, by omega⟩ = ow.recent} := fun y =>
        have hny : y.val ∉ satSet H s := (Finset.mem_sdiff.mp y.property).2
        let i := Classical.choose (hy_hit y.val hny)
        have hi := Classical.choose_spec (hy_hit y.val hny)
        ⟨i, hi.1.symm ▸ hny, hi.2⟩
      have hinj : Function.Injective f := fun y₁ y₂ heq => by
        apply Subtype.ext
        have h1 := (Classical.choose_spec (hy_hit y₁.val (Finset.mem_sdiff.mp y₁.property).2)).1
        have h2 := (Classical.choose_spec (hy_hit y₂.val (Finset.mem_sdiff.mp y₂.property).2)).1
        have hc : Classical.choose (hy_hit y₁.val (Finset.mem_sdiff.mp y₁.property).2) =
            Classical.choose (hy_hit y₂.val (Finset.mem_sdiff.mp y₂.property).2) :=
          congrArg Subtype.val heq
        rw [hc] at h1; exact h1.symm.trans h2
      have hle := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_coe, Fintype.card_subtype] at hle
      exact hle
  · intro hdir; exact Or.inl hdir

/-- Backward induction below `s`: if `¬ CascAt H s` and no `PS H j` for `j < s - 1`, then
    `Known H r` is purely direct for ALL `1 ≤ r ≤ s`! -/
theorem known_prefix_exact {H : Fin q → BgsChoice} (s : Fin 10) (hs : 1 ≤ s.val)
    (hmax : ∀ s' : Fin 10, s.val < s'.val → ¬ PS H s')
    (hncasc : ¬ CascAt H s hs)
    (hnpre : ∀ j : Fin 10, j.val + 1 < s.val → ¬ PS H j) :
    ∀ (r : Rounds), 1 ≤ r.val → r.val ≤ s.val → ∀ ow : Owner,
      Known H r ow ↔ ∃ i : Fin q, bgsOwner (H i) r = ow := by
  suffices ∀ (k : Nat), k < s.val → ∀ ow : Owner,
      Known H ⟨s.val - k, by unfold BGS_ROUNDS; omega⟩ ow ↔
        ∃ i : Fin q, bgsOwner (H i) ⟨s.val - k, by unfold BGS_ROUNDS; omega⟩ = ow by
    intro r hr1 hrs ow
    have hEq : (⟨s.val - (s.val - r.val), by unfold BGS_ROUNDS; omega⟩ : Rounds) = r :=
      Fin.ext (by dsimp only; omega)
    simpa only [hEq] using this (s.val - r.val) (by omega) ow
  intro k
  induction k with
  | zero => intro _ ow; exact known_below_rmax_exact s hs hmax hncasc ow
  | succ k ih =>
    intro hk ow
    rw [known_step H ⟨s.val - (k + 1), by omega⟩ ow]
    constructor
    · rintro (hdir | hall)
      · exact hdir
      · exfalso
        let j : Fin 10 := ⟨s.val - (k + 1) - 1, by omega⟩
        apply hnpre j (by dsimp only [j]; omega)
        refine ⟨ow.recent, fun y => ?_⟩
        have hy := (ih (by omega) (ow.shift y)).mp (by
          have heq : (⟨s.val - (k + 1) + 1, by unfold BGS_ROUNDS; omega⟩ : Rounds) =
              ⟨s.val - k, by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp only; omega)
          simpa only [heq] using hall y)
        obtain ⟨i, hi⟩ := hy
        refine ⟨i, ?_⟩
        have heq2 : (⟨s.val - k, by unfold BGS_ROUNDS; omega⟩ : Rounds) =
            ⟨j.val + 2, by unfold BGS_ROUNDS; dsimp only [j]; omega⟩ :=
          Fin.ext (by dsimp only [j]; omega)
        rw [heq2, bgsOwner_succ_eq_shift (H i) j ow y] at hi
        exact hi
    · intro hdir; exact Or.inl hdir

/-- **100%-Disjoint Per-`r_max` Firewall Partition Theorem:**
    Every physical forgery `bgsCovered H t` either has `¬ BU H ∧ ForgeDirectFrom H t 0` (main term)
    or falls into the disjoint `r_max = s.val + 1 ∈ 1..10` break-up clause! -/
theorem bgsCovered_partition_disjoint (H : Fin q → BgsChoice) (t : BgsChoice)
    (hcov : bgsCovered H t) :
    (¬ BU H ∧ ForgeDirectFrom H t 0) ∨
    (∃ s : Fin 10, PS H s ∧
      if hs3 : s.val < 3 then
        ForgeDirectFrom H t (s.val + 4)
      else if hs7 : s.val < 7 then
        (CascAt H s (by omega) ∨ (∃ j : Fin 10, j.val + 1 < s.val ∧ PS H j) ∨
          ForgePrefixDirect H t (s.val - 1)) ∧
        ForgeDirectFrom H t (s.val + 4)
      else
        CascAt H s (by omega) ∨ (∃ j : Fin 10, j.val + 1 < s.val ∧ PS H j) ∨
          ForgePrefixDirect H t 6) := by
  classical
  by_cases hbu : BU H
  · right
    -- Pick the LARGEST `s : Fin 10` such that `PS H s`!
    let S : Finset (Fin 10) := Finset.univ.filter fun s => PS H s
    have hne : S.Nonempty := by
      obtain ⟨s, hs⟩ := hbu; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
    let s := S.max' hne
    have hs_in : PS H s := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hmax : ∀ s' : Fin 10, s.val < s'.val → ¬ PS H s' := fun s' hlt hps => by
      have hle := Finset.le_max' S s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hps⟩)
      exact absurd hlt (not_lt.mpr hle)
    have hex_above := known_exact_from (H := H) (r_start := s.val + 2) (by omega)
      (fun s' hs' => hmax s' (by omega))
    have hsuf : ForgeDirectFrom H t (s.val + 4) := by
      refine ⟨fun r hr d => ?_, hcov.2⟩
      rcases hcov.1 r d with h1 | h2
      · exact Or.inl h1
      · refine Or.inr fun x hx => (hex_above ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩
          (by dsimp only; omega) _).mp (h2 x hx)
    refine ⟨s, hs_in, ?_⟩
    by_cases hs3 : s.val < 3
    · rw [dif_pos hs3]; exact hsuf
    · rw [dif_neg hs3]
      have hpre_or : ∀ k : Nat, k ≤ s.val - 1 →
          CascAt H s (by omega) ∨ (∃ j : Fin 10, j.val + 1 < s.val ∧ PS H j) ∨
            ForgePrefixDirect H t k := by
        intro k hk
        by_cases hc : CascAt H s (by omega)
        · exact Or.inl hc
        · by_cases hp : ∃ j : Fin 10, j.val + 1 < s.val ∧ PS H j
          · exact Or.inr (Or.inl hp)
          · right; right
            push Not at hp
            have hex_pre := known_prefix_exact s (by omega) hmax hc hp
            intro r hr d
            rcases hcov.1 r d with h1 | h2
            · exact Or.inl h1
            · refine Or.inr fun x hx => (hex_pre ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩
                (by dsimp only; omega) (by dsimp only; omega) _).mp (h2 x hx)
      by_cases hs7 : s.val < 7
      · rw [dif_pos hs7]; exact ⟨hpre_or (s.val - 1) le_rfl, hsuf⟩
      · rw [dif_neg hs7]; exact hpre_or 6 (by omega)
  · left
    refine ⟨hbu, ?_, hcov.2⟩
    have hno : ∀ s : Fin 10, 1 ≤ s.val + 1 → ¬ PS H s := fun s _ hs => hbu ⟨s, hs⟩
    have hex := known_exact_from (H := H) (r_start := 1) le_rfl hno
    intro r _ d
    rcases hcov.1 r d with h1 | h2
    · exact Or.inl h1
    · refine Or.inr fun x hx => (hex ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩
        (by dsimp only; omega) _).mp (h2 x hx)

/-! ### 4. Exact Probability Bounds for `PairSurj` and `CascAt` -/

/-- Uniform expectation of `PairSurj a b` over `(a, b) : (Fin q → Nibble) × (Fin q → Nibble)`. -/
theorem umean_pairSurj_le_p16Ub :
    umean ((Fin q → Nibble) × (Fin q → Nibble))
      (fun p => by classical exact if PairSurj p.1 p.2 then (1 : ℚ) else 0) ≤
      (p16Ub q : ℚ) / (UNIT : ℚ) := by
  classical
  let e : ((Fin q → Nibble) × (Fin q → Nibble)) ≃ (Fin q → Fin 16 × Fin 16) := {
    toFun := fun p i => (p.1 i, p.2 i)
    invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun _ => rfl
  }
  have heq : umean ((Fin q → Nibble) × (Fin q → Nibble))
        (fun p => if PairSurj p.1 p.2 then (1 : ℚ) else 0) =
      umean (Fin q → Fin 16 × Fin 16)
        (fun f => if ∃ o : Fin 16, ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x) then (1 : ℚ) else 0) := by
    rw [← umean_equiv e]
    refine umean_congr fun p => ?_
    have hiff : PairSurj p.1 p.2 ↔ ∃ o : Fin 16, ∀ x : Fin 16, ∃ i : Fin q, e p i = (o, x) := by
      simp [PairSurj, e, Prod.ext_iff]
    by_cases h : PairSurj p.1 p.2
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  rw [heq]
  unfold umean
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Fintype.card (Fin q → Fin 16 × Fin 16) : ℚ) = (256 : ℚ) ^ q := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]; norm_num
  rw [hcard]
  exact card_existsOwnerAll16_le_p16Ub q

/-- Binomial tail for a single fixed target nibble `x : Fin 16` on a fixed subset `R : Finset (Fin q)`
    with `R.card ≤ rem`: `Pr_v[need ≤ |{i ∈ R | v i = x}|] ≤ ∑ j ∈ Ioc (need - 1) rem, binom16Q rem j`. -/
private theorem umean_hitCount_ge_le (R : Finset (Fin q)) (x : Nibble) (need : Nat) (hneed : 1 ≤ need) :
    umean (Fin q → Nibble)
      (fun v => by classical exact if need ≤ (R.filter fun i => v i = x).card then (1 : ℚ) else 0) =
      ∑ j ∈ Finset.Ioc (need - 1) R.card, binom16Q R.card j := by
  classical
  -- Split `Fin q → Nibble` into `(R → Nibble) × ({i // i ∉ R} → Nibble)`.
  let e : (Fin q → Nibble) ≃ ({i : Fin q // i ∈ R} → Nibble) × ({i : Fin q // i ∉ R} → Nibble) := {
    toFun := fun v => (fun i => v i.val, fun i => v i.val)
    invFun := fun p i => if hi : i ∈ R then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
    left_inv := fun v => by funext i; dsimp only; split_ifs <;> rfl
    right_inv := fun p => Prod.ext (by funext ⟨i, hi⟩; simp [hi]) (by funext ⟨i, hi⟩; simp [hi])
  }
  rw [← umean_equiv e.symm, umean_prod]
  have hindep : ∀ (a : {i : Fin q // i ∈ R} → Nibble) (b : {i : Fin q // i ∉ R} → Nibble),
      (R.filter fun i => e.symm (a, b) i = x).card = (Finset.univ.filter fun i : {i : Fin q // i ∈ R} => a i = x).card := by
    intro a b
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h2 := (Finset.mem_filter.mp hi).2
      simpa [e, (Finset.mem_filter.mp hi).1] using h2
    · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
    · intro ⟨i, hiR⟩ hj
      refine ⟨i, Finset.mem_filter.mpr ⟨hiR, ?_⟩, rfl⟩
      have h2 := (Finset.mem_filter.mp hj).2
      simpa [e, hiR] using h2
  have hconst : umean ({i : Fin q // i ∈ R} → Nibble)
      (fun a => umean ({i : Fin q // i ∉ R} → Nibble)
        (fun b => if need ≤ (R.filter fun i => e.symm (a, b) i = x).card then (1 : ℚ) else 0)) =
      umean ({i : Fin q // i ∈ R} → Nibble)
        (fun a => if need ≤ (Finset.univ.filter fun i : {i : Fin q // i ∈ R} => a i = x).card then (1 : ℚ) else 0) := by
    refine umean_congr fun a => ?_
    rw [umean_congr fun b => by rw [hindep a b], umean_const]
  rw [hconst]
  -- Partition `a : R → Nibble` by the hit subset `S = {i | a i = x}` of size `j ∈ Ioc (need - 1) R.card`.
  unfold umean
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let hitOf (a : {i : Fin q // i ∈ R} → Nibble) : Finset {i : Fin q // i ∈ R} :=
    Finset.univ.filter fun i => a i = x
  have hfib : (Finset.univ.filter fun a : {i : Fin q // i ∈ R} → Nibble => need ≤ (hitOf a).card).card =
      ∑ j ∈ Finset.Ioc (need - 1) R.card, R.card.choose j * 15 ^ (R.card - j) := by
    have hpart : (Finset.univ.filter fun a : {i : Fin q // i ∈ R} → Nibble => need ≤ (hitOf a).card) =
        (Finset.Ioc (need - 1) R.card).biUnion fun j =>
          (Finset.univ.powersetCard j).biUnion fun S =>
            Finset.univ.filter fun a : {i : Fin q // i ∈ R} → Nibble => hitOf a = S := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Ioc, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro h
        have hle : (hitOf a).card ≤ R.card := by
          simpa [Fintype.card_coe] using Finset.card_le_univ (hitOf a)
        exact ⟨(hitOf a).card, ⟨by omega, hle⟩, hitOf a, rfl, rfl⟩
      · rintro ⟨j, ⟨hj1, _⟩, S, hSc, rfl⟩; omega
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_biUnion]
      · have hS : ∀ S ∈ (Finset.univ : Finset {i : Fin q // i ∈ R}).powersetCard j,
            (Finset.univ.filter fun a : {i : Fin q // i ∈ R} → Nibble => hitOf a = S).card =
              15 ^ (R.card - j) := by
          intro S hS
          have hSc : S.card = j := (Finset.mem_powersetCard.mp hS).2
          have hbij : (Finset.univ.filter fun a : {i : Fin q // i ∈ R} → Nibble => hitOf a = S).card =
              Fintype.card ({i : {i : Fin q // i ∈ R} // i ∉ S} → {y : Nibble // y ≠ x}) := by
            rw [← Finset.card_univ]
            refine Finset.card_bij
              (fun a ha i => ⟨a i.val, fun heq => by
                have hm : i.val ∈ hitOf a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
                rw [(Finset.mem_filter.mp ha).2] at hm; exact i.property hm⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a₁ ha₁ a₂ ha₂ heq => by
                funext i
                by_cases hi : i ∈ S
                · have h1 := (Finset.mem_filter.mp (show i ∈ hitOf a₁ from (Finset.mem_filter.mp ha₁).2.symm ▸ hi)).2
                  have h2 := (Finset.mem_filter.mp (show i ∈ hitOf a₂ from (Finset.mem_filter.mp ha₂).2.symm ▸ hi)).2
                  exact h1.trans h2.symm
                · exact congrArg Subtype.val (congrFun heq ⟨i, hi⟩))
              (fun g _ => ⟨fun i => if hi : i ∈ S then x else (g ⟨i, hi⟩).val,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  ext i; simp only [hitOf, Finset.mem_filter, Finset.mem_univ, true_and]
                  split_ifs with hi
                  · simp [hi]
                  · simp [hi, (g ⟨i, hi⟩).property]⟩,
                by funext ⟨i, hi⟩; apply Subtype.ext; simp [hi]⟩)
          rw [hbij, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
            Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, Fintype.card_unique, hSc]
        rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      · intro S₁ _ S₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro a h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro a h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨S₁, hS1, ha1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨S₂, hS2, ha2⟩
      have heqS : S₁ = S₂ := (Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2
      exact hne ((Finset.mem_powersetCard.mp hS1).2.symm.trans (heqS ▸ (Finset.mem_powersetCard.mp hS2).2))
  rw [hfib, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  simp only [binom16Q, Nat.cast_sum, Finset.sum_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Monotonicity of the binomial upper tail `Pr[Bin(n, 1/16) ≥ need]` in the trial count `n`. -/
private theorem binom16Q_tail_mono {n₁ n₂ need : Nat} (hn : n₁ ≤ n₂) (hneed : 1 ≤ need) :
    ∑ j ∈ Finset.Ioc (need - 1) n₁, binom16Q n₁ j ≤
      ∑ j ∈ Finset.Ioc (need - 1) n₂, binom16Q n₂ j := by
  classical
  let R₁ : Finset (Fin n₂) := Finset.univ.filter fun i => i.val < n₁
  have hR1 : R₁.card = n₁ := by
    refine (Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin n₁))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)).trans ?_
    simp
  have h1 := umean_hitCount_ge_le R₁ ⟨0, by decide⟩ need hneed
  have h2 := umean_hitCount_ge_le (Finset.univ : Finset (Fin n₂)) ⟨0, by decide⟩ need hneed
  rw [hR1] at h1
  rw [Finset.card_univ, Fintype.card_fin] at h2
  rw [← h1, ← h2]
  refine umean_mono fun v => ?_
  have hsub : (R₁.filter fun i => v i = ⟨0, by decide⟩).card ≤
      (Finset.univ.filter fun i : Fin n₂ => v i = ⟨0, by decide⟩).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  split_ifs with ha hb
  · exact le_rfl
  · omega
  · norm_num
  · exact le_rfl

/-- Saturated nibbles of a pair `(a, b : Fin q → Nibble)`. -/
noncomputable def satSetPair (a b : Fin q → Nibble) : Finset Nibble := by
  classical exact Finset.univ.filter fun y => ∀ z : Nibble, ∃ i : Fin q, a i = y ∧ b i = z

/-- Remaining query indices not hitting `satSetPair a b`. -/
noncomputable def remSetPair (a b : Fin q → Nibble) : Finset (Fin q) := by
  classical exact Finset.univ.filter fun i => a i ∉ satSetPair a b

section ClassicalCasc
attribute [local instance] Classical.propDecidable

/-- Conditional cascade probability bound: for ANY fixed `a, b : Fin q → Nibble` (`q ≤ Q_CUT`)
    satisfying `PairSurj a b` (so `satSetPair a b` has size `1 ≤ k ≤ 4`), averaging over the
    independent prior coordinate `v : Fin q → Nibble` gives probability `≤ pCascUb q / UNIT`. -/
theorem umean_casc_cond_le (hq : q ≤ Q_CUT) (a b : Fin q → Nibble) (hps : PairSurj a b) :
    umean (Fin q → Nibble)
      (fun v => if ∃ x : Nibble, 16 - (satSetPair a b).card ≤ ((remSetPair a b).filter fun i => v i = x).card then (1 : ℚ) else 0) ≤
      (pCascUb q : ℚ) / (UNIT : ℚ) := by
  set sat := satSetPair a b with hsat_def
  set R := remSetPair a b with hR_def
  have hmem_sat : ∀ y : Nibble, y ∈ sat ↔ ∀ z : Nibble, ∃ i : Fin q, a i = y ∧ b i = z := fun y => by
    rw [hsat_def, satSetPair]; simp
  have hmem_R : ∀ i : Fin q, i ∈ R ↔ a i ∉ sat := fun i => by
    rw [hR_def, remSetPair, ← hsat_def]; simp
  have hk1 : 1 ≤ sat.card := by
    obtain ⟨x, hx⟩ := hps
    exact Finset.card_pos.mpr ⟨x, (hmem_sat x).mpr hx⟩
  have hsat_le_q : 16 * sat.card ≤ (Finset.univ.filter fun i : Fin q => a i ∈ sat).card := by
    have hpart : (Finset.univ.filter fun i : Fin q => a i ∈ sat) =
        sat.biUnion (fun y => Finset.univ.filter fun i : Fin q => a i = y) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hy, heq⟩ => heq ▸ hy⟩
    rw [hpart, Finset.card_biUnion]
    · calc 16 * sat.card = ∑ _y ∈ sat, 16 := by simp [Nat.mul_comm]
        _ ≤ ∑ y ∈ sat, (Finset.univ.filter fun i : Fin q => a i = y).card := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hsat : ∀ z : Nibble, ∃ i : Fin q, a i = y ∧ b i = z := (hmem_sat y).mp hy
            let pick : Nibble → {i : Fin q // a i = y} := fun z =>
              ⟨Classical.choose (hsat z), (Classical.choose_spec (hsat z)).1⟩
            have hinj : Function.Injective pick := fun z₁ z₂ heq => by
              have h1 := (Classical.choose_spec (hsat z₁)).2
              have h2 := (Classical.choose_spec (hsat z₂)).2
              have hc : Classical.choose (hsat z₁) = Classical.choose (hsat z₂) := congrArg Subtype.val heq
              rw [hc] at h1; exact h1.symm.trans h2
            simpa [Fintype.card_fin, Fintype.card_subtype] using Fintype.card_le_of_injective pick hinj
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
    (p := fun i : Fin q => a i ∈ sat)
  rw [Finset.card_univ, Fintype.card_fin] at hcompl
  have h16kq : 16 * sat.card ≤ q := by omega
  have hR_eq : R = Finset.univ.filter fun i : Fin q => a i ∉ sat := by
    ext i; simp [hmem_R]
  have hRle : R.card ≤ q - 16 * sat.card := by rw [hR_eq]; omega
  have hsat16 : sat.card ≤ 16 := by simpa [Fintype.card_fin] using Finset.card_le_univ sat
  by_cases hneed_le : 16 - sat.card ≤ q - 16 * sat.card
  · have hneed1 : 1 ≤ 16 - sat.card := by unfold Q_CUT at hq; omega
    have hle1 : umean (Fin q → Nibble)
        (fun v => if ∃ x : Nibble, 16 - sat.card ≤ (R.filter fun i => v i = x).card then (1 : ℚ) else 0) ≤ 1 :=
      umean_le_one_of_ind _
    have hunion : umean (Fin q → Nibble)
        (fun v => if ∃ x : Nibble, 16 - sat.card ≤ (R.filter fun i => v i = x).card then (1 : ℚ) else 0) ≤
        (16 : ℚ) * ∑ j ∈ Finset.Ioc (16 - sat.card - 1) (q - 16 * sat.card), binom16Q (q - 16 * sat.card) j := by
      calc umean (Fin q → Nibble)
            (fun v => if ∃ x : Nibble, 16 - sat.card ≤ (R.filter fun i => v i = x).card then (1 : ℚ) else 0)
          ≤ umean (Fin q → Nibble)
              (fun v => ∑ x : Nibble, if 16 - sat.card ≤ (R.filter fun i => v i = x).card then (1 : ℚ) else 0) := by
            refine umean_mono fun v => ?_
            by_cases h : ∃ x : Nibble, 16 - sat.card ≤ (R.filter fun i => v i = x).card
            · rw [if_pos h]
              obtain ⟨x, hx⟩ := h
              let g : Nibble → ℚ := fun y => if 16 - sat.card ≤ (R.filter fun i => v i = y).card then (1 : ℚ) else 0
              have hg0 : ∀ y ∈ (Finset.univ : Finset Nibble), 0 ≤ g y := fun y _ => by
                dsimp only [g]; by_cases hy : 16 - sat.card ≤ (R.filter fun i => v i = y).card
                · rw [if_pos hy]; exact zero_le_one
                · rw [if_neg hy]
              have hgx : (1 : ℚ) = g x := by dsimp only [g]; rw [if_pos hx]
              exact hgx.le.trans (Finset.single_le_sum hg0 (Finset.mem_univ x))
            · rw [if_neg h]
              refine Finset.sum_nonneg fun y _ => ?_
              by_cases hy : 16 - sat.card ≤ (R.filter fun i => v i = y).card
              · rw [if_pos hy]; exact zero_le_one
              · rw [if_neg hy]
        _ = ∑ x : Nibble, umean (Fin q → Nibble)
              (fun v => if 16 - sat.card ≤ (R.filter fun i => v i = x).card then (1 : ℚ) else 0) := umean_sum _ _
        _ = ∑ _x : Nibble, ∑ j ∈ Finset.Ioc (16 - sat.card - 1) R.card, binom16Q R.card j :=
            Finset.sum_congr rfl fun x _ => by
              have hu := umean_hitCount_ge_le R x (16 - sat.card) hneed1
              refine (umean_congr fun v => ?_).trans hu
              by_cases h : 16 - sat.card ≤ (R.filter fun i => v i = x).card <;> simp [h]
        _ = (16 : ℚ) * ∑ j ∈ Finset.Ioc (16 - sat.card - 1) R.card, binom16Q R.card j := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 : ℚ) * ∑ j ∈ Finset.Ioc (16 - sat.card - 1) (q - 16 * sat.card), binom16Q (q - 16 * sat.card) j :=
            mul_le_mul_of_nonneg_left (binom16Q_tail_mono hRle hneed1) (by norm_num)
    exact (le_min hle1 hunion).trans (pCascUb_sound hk1 h16kq hneed_le)
  · have hzero : umean (Fin q → Nibble)
        (fun v => if ∃ x : Nibble, 16 - sat.card ≤ (R.filter fun i => v i = x).card then (1 : ℚ) else 0) = 0 := by
      rw [umean_congr (g := fun _ => (0 : ℚ)) fun v => by
        rw [if_neg]; rintro ⟨x, hx⟩
        have hle := Finset.card_filter_le R (fun i => v i = x)
        omega]
      exact umean_const _ 0
    rw [hzero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end ClassicalCasc

/-! ### 5. Deterministic 6-Pair Odd-Round Owner Bound (`B6`) for Every Fixed `H` -/

/-- Good owner at an odd guardless round `r ∈ {1, 3, 5, 7, 9}`: either directly hit by `H`, or its
    `recent` nibble is hit at least 15 times by `H` in coordinate `leaves0 (r - 1)`. -/
def GoodOddOwner (H : Fin q → BgsChoice) (r : Fin 11) (hr : 1 ≤ r.val) (ow : Owner) : Prop :=
  (∃ i : Fin q, bgsOwner (H i) ⟨r.val, by unfold BGS_ROUNDS; omega⟩ = ow) ∨
  15 ≤ (Finset.univ.filter fun i : Fin q => (H i).leaves0 ⟨r.val - 1, by omega⟩ = ow.recent).card

theorem coveredGLDirect_implies_goodOdd (H : Fin q → BgsChoice) (t : BgsChoice)
    (r : Fin 11) (hr : 1 ≤ r.val) (hcov : coveredGLDirect H t r) :
    GoodOddOwner H r hr (bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩) := by
  classical
  by_cases hhit : ∃ i : Fin q, bgsOwner (H i) ⟨r.val, by unfold BGS_ROUNDS; omega⟩ =
      bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩
  · exact Or.inl hhit
  · right
    -- Every `x ≠ t.leaves0 r` lies in `inSibBlock d (t.leaves0 r)` for some `d`, so must be hit at `r + 1`!
    have hall : ∀ x : Nibble, x ≠ t.leaves0 r →
        ∃ i : Fin q, (H i).leaves0 ⟨r.val - 1, by omega⟩ =
            (bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩).recent ∧
          (H i).leaves0 r = x := by
      intro x hx
      obtain ⟨d, hd⟩ := inSibBlock_exists_of_ne (t.leaves0 r) x hx
      rcases hcov d with ⟨i, hi, _⟩ | hcross
      · exact absurd ⟨i, hi⟩ hhit
      · obtain ⟨i, hi⟩ := hcross x hd
        have heq : (⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩ : Rounds) =
            ⟨(r.val - 1) + 2, by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, bgsOwner_succ_eq_shift (H i) ⟨r.val - 1, by omega⟩ _ x] at hi
        have he2 : (⟨r.val - 1 + 1, by omega⟩ : Fin 11) = r := Fin.ext (by dsimp only; omega)
        rw [he2] at hi
        exact ⟨i, hi⟩
    let pick : {x : Nibble // x ≠ t.leaves0 r} →
        {i : Fin q // (H i).leaves0 ⟨r.val - 1, by omega⟩ =
          (bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩).recent} := fun x =>
      ⟨Classical.choose (hall x.val x.property), (Classical.choose_spec (hall x.val x.property)).1⟩
    have hinj : Function.Injective pick := fun x₁ x₂ heq => by
      apply Subtype.ext
      have h1 := (Classical.choose_spec (hall x₁.val x₁.property)).2
      have h2 := (Classical.choose_spec (hall x₂.val x₂.property)).2
      have hc : Classical.choose (hall x₁.val x₁.property) =
          Classical.choose (hall x₂.val x₂.property) := congrArg Subtype.val heq
      rw [hc] at h1; exact h1.symm.trans h2
    have hle := Fintype.card_le_of_injective pick hinj
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, Fintype.card_subtype] at hle
    exact hle

theorem card_goodOddOwner_le (H : Fin q → BgsChoice) (r : Fin 11) (hr : 1 ≤ r.val) :
    (by classical exact (Finset.univ.filter (GoodOddOwner H r hr)).card) ≤
      min 256 (q + 16 * (q / 15)) := by
  classical
  refine le_min ?_ ?_
  · have hcu := Finset.card_le_univ (Finset.univ.filter (GoodOddOwner H r hr))
    have hco : Fintype.card Owner = 256 := by decide
    omega
  · let A : Finset Owner := Finset.univ.image fun i : Fin q =>
      bgsOwner (H i) ⟨r.val, by unfold BGS_ROUNDS; omega⟩
    let heavy : Finset Nibble := Finset.univ.filter fun u : Nibble =>
      15 ≤ (Finset.univ.filter fun i : Fin q => (H i).leaves0 ⟨r.val - 1, by omega⟩ = u).card
    let B : Finset Owner := Finset.univ.filter fun ow : Owner => ow.recent ∈ heavy
    have hsub : Finset.univ.filter (GoodOddOwner H r hr) ⊆ A ∪ B := by
      intro ow how
      rcases (Finset.mem_filter.mp how).2 with ⟨i, hi⟩ | hh
      · exact Finset.mem_union_left B (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩)
    have hA : A.card ≤ q := by
      calc A.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
        _ = q := by simp
    have hheavy : heavy.card ≤ q / 15 := by
      have hmul : 15 * heavy.card ≤ q := by
        calc 15 * heavy.card = ∑ _u ∈ heavy, 15 := by simp [Nat.mul_comm]
          _ ≤ ∑ u ∈ heavy, (Finset.univ.filter fun i : Fin q => (H i).leaves0 ⟨r.val - 1, by omega⟩ = u).card :=
              Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
          _ = (heavy.biUnion fun u => Finset.univ.filter fun i : Fin q => (H i).leaves0 ⟨r.val - 1, by omega⟩ = u).card := by
              rw [Finset.card_biUnion]
              intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro i h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          _ ≤ Fintype.card (Fin q) := Finset.card_le_univ _
          _ = q := Fintype.card_fin q
      exact Nat.le_div_iff_mul_le (by decide : 0 < 15) |>.mpr (by omega)
    have hB : B.card = 16 * heavy.card := by
      let e : Owner ≃ Nibble × Nibble := {
        toFun := fun ow => (ow.older, ow.recent)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
      }
      have hbij : B.card = ((Finset.univ : Finset Nibble) ×ˢ heavy).card := by
        refine Finset.card_bij (fun ow _ => (ow.older, ow.recent)) ?_ ?_ ?_
        · intro ow how; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp how).2⟩
        · intro o₁ _ o₂ _ h; cases o₁; cases o₂; simp only [Prod.mk.injEq] at h; rw [h.1, h.2]
        · intro p hp; exact ⟨⟨p.1, p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp hp).2⟩, rfl⟩
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (by omega))

theorem card_hitOwner11_le (H : Fin q → BgsChoice) :
    (by classical exact (Finset.univ.filter fun ow : Owner => ∃ i : Fin q, bgsOwner (H i) ⟨11, by decide⟩ = ow).card) ≤
      min 256 q := by
  classical
  refine le_min ?_ ?_
  · have hcu := Finset.card_le_univ (Finset.univ.filter fun ow : Owner => ∃ i : Fin q, bgsOwner (H i) ⟨11, by decide⟩ = ow)
    have hco : Fintype.card Owner = 256 := by decide
    omega
  · let A : Finset Owner := Finset.univ.image fun i : Fin q => bgsOwner (H i) ⟨11, by decide⟩
    have hsub : (Finset.univ.filter fun ow : Owner => ∃ i : Fin q, bgsOwner (H i) ⟨11, by decide⟩ = ow) ⊆ A := by
      intro ow how; obtain ⟨i, hi⟩ := (Finset.mem_filter.mp how).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    calc _ ≤ A.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
      _ = q := by simp

/-- **Deterministic 6-Pair Odd-Round Owner Bound (`B6`)** for EVERY fixed `H : Fin q → BgsChoice`!
    Eliminates `PairDP` / `RhoB2` completely with +6.46 bits of slack (`m2 ≤ 2^-169.86`). -/
theorem umean_forgeDirect0_le_B6 (H : Fin q → BgsChoice) :
    umean BgsChoice (fun t => by classical exact if ForgeDirectFrom H t 0 then (1 : ℚ) else 0) ≤
      ((min 256 (q + 16 * (q / 15)) : Nat) : ℚ) ^ 5 * ((min 256 q : Nat) : ℚ) / (256 : ℚ) ^ 6 := by
  classical
  -- Decompose `BgsChoice` into the 6 independent odd/final owners `(ow1, ow3, ow5, ow7, ow9, ow11)` × remaining fields.
  let Rest := Fin 4 × BgsRank0 × (Fin 10 → BgsRankM) × Fin BGS_NL
  let e : BgsChoice ≃ (Owner × Owner × Owner × Owner × Owner × Owner) × Rest := {
    toFun := fun t =>
      ((⟨t.uInit, t.leaves0 ⟨0, by decide⟩⟩,
        ⟨t.leaves0 ⟨1, by decide⟩, t.leaves0 ⟨2, by decide⟩⟩,
        ⟨t.leaves0 ⟨3, by decide⟩, t.leaves0 ⟨4, by decide⟩⟩,
        ⟨t.leaves0 ⟨5, by decide⟩, t.leaves0 ⟨6, by decide⟩⟩,
        ⟨t.leaves0 ⟨7, by decide⟩, t.leaves0 ⟨8, by decide⟩⟩,
        ⟨t.leaves0 ⟨9, by decide⟩, t.leaves0 ⟨10, by decide⟩⟩),
       (t.leaf11, t.rk0, t.rkM, t.rk11))
    invFun := fun ⟨(o1, o3, o5, o7, o9, o11), (l11, r0, rM, r11)⟩ =>
      { uInit := o1.older
        leaves0 := fun k =>
          match k.val with
          | 0 => o1.recent | 1 => o3.older | 2 => o3.recent
          | 3 => o5.older | 4 => o5.recent | 5 => o7.older | 6 => o7.recent
          | 7 => o9.older | 8 => o9.recent | 9 => o11.older | _ => o11.recent
        leaf11 := l11
        rk0 := r0
        rkM := rM
        rk11 := r11 }
    left_inv := fun t => by
      cases t with | mk u lv l11 r0 rM r11 =>
      dsimp only; congr 1; funext k; rcases k with ⟨kv, hkv⟩
      interval_cases kv <;> rfl
    right_inv := fun ⟨(o1, o3, o5, o7, o9, o11), (l11, r0, rM, r11)⟩ => by
      cases o1; cases o3; cases o5; cases o7; cases o9; cases o11; rfl
  }
  let P1 : Owner → Prop := GoodOddOwner H ⟨1, by decide⟩ (by decide)
  let P3 : Owner → Prop := GoodOddOwner H ⟨3, by decide⟩ (by decide)
  let P5 : Owner → Prop := GoodOddOwner H ⟨5, by decide⟩ (by decide)
  let P7 : Owner → Prop := GoodOddOwner H ⟨7, by decide⟩ (by decide)
  let P9 : Owner → Prop := GoodOddOwner H ⟨9, by decide⟩ (by decide)
  let P11 : Owner → Prop := fun ow => ∃ i : Fin q, bgsOwner (H i) ⟨11, by decide⟩ = ow
  have hle_pt : ∀ t : BgsChoice,
      (if ForgeDirectFrom H t 0 then (1 : ℚ) else 0) ≤
      (if P1 (e t).1.1 then (1 : ℚ) else 0) *
      ((if P3 (e t).1.2.1 then (1 : ℚ) else 0) *
      ((if P5 (e t).1.2.2.1 then (1 : ℚ) else 0) *
      ((if P7 (e t).1.2.2.2.1 then (1 : ℚ) else 0) *
      ((if P9 (e t).1.2.2.2.2.1 then (1 : ℚ) else 0) *
       (if P11 (e t).1.2.2.2.2.2 then (1 : ℚ) else 0))))) := by
    intro t
    by_cases hf : ForgeDirectFrom H t 0
    · have h1 : P1 (e t).1.1 := coveredGLDirect_implies_goodOdd H t ⟨1, by decide⟩ (by decide) (hf.1 ⟨1, by decide⟩ (by decide))
      have h3 : P3 (e t).1.2.1 := coveredGLDirect_implies_goodOdd H t ⟨3, by decide⟩ (by decide) (hf.1 ⟨3, by decide⟩ (by decide))
      have h5 : P5 (e t).1.2.2.1 := coveredGLDirect_implies_goodOdd H t ⟨5, by decide⟩ (by decide) (hf.1 ⟨5, by decide⟩ (by decide))
      have h7 : P7 (e t).1.2.2.2.1 := coveredGLDirect_implies_goodOdd H t ⟨7, by decide⟩ (by decide) (hf.1 ⟨7, by decide⟩ (by decide))
      have h9 : P9 (e t).1.2.2.2.2.1 := coveredGLDirect_implies_goodOdd H t ⟨9, by decide⟩ (by decide) (hf.1 ⟨9, by decide⟩ (by decide))
      have h11 : P11 (e t).1.2.2.2.2.2 := by
        obtain ⟨i, hi, _⟩ := hf.2 ⟨0, by decide⟩; exact ⟨i, hi⟩
      simp [hf, h1, h3, h5, h7, h9, h11]
    · rw [if_neg hf]
      exact mul_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)))))
  have hco : (Fintype.card Owner : ℚ) = 256 := by
    have : Fintype.card Owner = 256 := by decide
    exact_mod_cast this
  have hbound_odd : ∀ (r : Fin 11) (hr : 1 ≤ r.val),
      umean Owner (fun ow => if GoodOddOwner H r hr ow then (1 : ℚ) else 0) ≤
        ((min 256 (q + 16 * (q / 15)) : Nat) : ℚ) / 256 := by
    intro r hr
    unfold umean
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hco]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_goodOddOwner_le H r hr) (by norm_num)
  have hbound_11 : umean Owner (fun ow => if P11 ow then (1 : ℚ) else 0) ≤
      ((min 256 q : Nat) : ℚ) / 256 := by
    unfold umean
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hco]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_hitOwner11_le H) (by norm_num)
  let g1 : Owner × Owner × Owner × Owner × Owner × Owner → ℚ := fun a =>
    (if P1 a.1 then (1 : ℚ) else 0) *
    ((if P3 a.2.1 then (1 : ℚ) else 0) *
    ((if P5 a.2.2.1 then (1 : ℚ) else 0) *
    ((if P7 a.2.2.2.1 then (1 : ℚ) else 0) *
    ((if P9 a.2.2.2.2.1 then (1 : ℚ) else 0) *
     (if P11 a.2.2.2.2.2 then (1 : ℚ) else 0)))))
  have hprod_eq : umean BgsChoice (fun t => g1 (e t).1) =
      umean Owner (fun ow => if P1 ow then (1 : ℚ) else 0) *
      (umean Owner (fun ow => if P3 ow then (1 : ℚ) else 0) *
      (umean Owner (fun ow => if P5 ow then (1 : ℚ) else 0) *
      (umean Owner (fun ow => if P7 ow then (1 : ℚ) else 0) *
      (umean Owner (fun ow => if P9 ow then (1 : ℚ) else 0) *
       umean Owner (fun ow => if P11 ow then (1 : ℚ) else 0))))) := by
    have hneR : Nonempty Rest := ⟨(⟨0, by decide⟩, ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩)⟩
    rw [umean_equiv e (fun p => g1 p.1), @umean_prod_fst _ Rest _ _ hneR g1]
    have h6 : ∀ (f1 f2 f3 f4 f5 f6 : Owner → ℚ),
        umean (Owner × Owner × Owner × Owner × Owner × Owner)
          (fun a => f1 a.1 * (f2 a.2.1 * (f3 a.2.2.1 * (f4 a.2.2.2.1 * (f5 a.2.2.2.2.1 * f6 a.2.2.2.2.2))))) =
        umean Owner f1 * (umean Owner f2 * (umean Owner f3 * (umean Owner f4 * (umean Owner f5 * umean Owner f6)))) := by
      intro f1 f2 f3 f4 f5 f6
      simp only [umean_prod, umean_mul_left, umean_mul_right]
    exact h6 (fun o => if P1 o then 1 else 0) (fun o => if P3 o then 1 else 0)
      (fun o => if P5 o then 1 else 0) (fun o => if P7 o then 1 else 0)
      (fun o => if P9 o then 1 else 0) (fun o => if P11 o then 1 else 0)
  refine (umean_mono hle_pt).trans ?_
  change umean BgsChoice (fun t => g1 (e t).1) ≤ _
  rw [hprod_eq]
  have ha_nn : (0 : ℚ) ≤ ((min 256 (q + 16 * (q / 15)) : Nat) : ℚ) / 256 :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hnn : ∀ (P : Owner → Prop) [DecidablePred P], 0 ≤ umean Owner (fun ow => if P ow then (1 : ℚ) else 0) :=
    fun P _ => umean_nonneg fun _ => by split_ifs <;> norm_num
  have hm := mul_le_mul (hbound_odd ⟨1, by decide⟩ (by decide))
    (mul_le_mul (hbound_odd ⟨3, by decide⟩ (by decide))
      (mul_le_mul (hbound_odd ⟨5, by decide⟩ (by decide))
        (mul_le_mul (hbound_odd ⟨7, by decide⟩ (by decide))
          (mul_le_mul (hbound_odd ⟨9, by decide⟩ (by decide)) hbound_11 (hnn P11) ha_nn)
          (mul_nonneg (hnn P9) (hnn P11)) ha_nn)
        (mul_nonneg (hnn P7) (mul_nonneg (hnn P9) (hnn P11))) ha_nn)
      (mul_nonneg (hnn P5) (mul_nonneg (hnn P7) (mul_nonneg (hnn P9) (hnn P11)))) ha_nn)
    (mul_nonneg (hnn P3) (mul_nonneg (hnn P5) (mul_nonneg (hnn P7) (mul_nonneg (hnn P9) (hnn P11))))) ha_nn
  refine hm.trans (le_of_eq ?_)
  ring

end FiniteCascade

end ShrincsGolfCandidate.M167_2832.OccFirewall
