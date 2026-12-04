/-
PLANNING SKELETON (ARCH stream). Never submitted. No `sorry` in this file.

Gap (ii) of the plan (independence of sequential retry loops for the moment budget), at the abstract
level CLOSED here: `GrindMoment.expectedValue_mul_pow_tries_le` (proved) says that on a uniform table a
search factors out of any weight that ignores its input domain,

    E[ W · z^tries ] ≤ E[W] · (1-ρ) z / (1 - ρ z),

whatever the cutoff. Its core is `sum_weighted_fails`: a weight that ignores the domain is independent of
"the first k tries are rejected" (the table split of KT-1, with a weight).

Second level of the signing-budget field. `SignMomentBound` (what `Certificate.compressionBudgets_of`
consumes) is derived, without `sorry`, from
* `TriesMoment`: for a uniform table, `E[z^T] ≤ G_D · G_0 · G_1 · G_2 · G_3`, `T` the search tries of one
  signing run, `z = 2^(16/B)`, `G = (1-ρ) z / (1 - ρ z)` the untruncated factor of each search;
* `BudgetNumeric`: `z^c0 · G_D · G_0 · G_1 · G_2 · G_3 ≤ 2^16` (`2^15.7375` for the frozen set; KT-2's
  `budget_instance` is the same inequality for another instance, in the reals).

How `TriesMoment` follows from the lemma (plan, stream PROB): peel the searches from the last to the
first. The layer-`i` search of a signing run is ONE adaptive search of the kill test whose domain is "all
ODIG inputs of layer `i`": the key on the path is chosen by the accepted digest, a tag-14 answer outside
that domain. The weight `z^(tries of the other searches)` ignores that domain (layer domains are
disjoint, digest inputs have tag 14, the signed values never depend on tag-5 answers:
`SearchFacts.layerMessage_local`), so the lemma factors the last search out; four more applications
finish. The lemma's `tries` is any count dominated by the rejection structure, so `Spec.tries`
(`Nat.find`) plugs in directly. No sequential-oracle argument and no cache invariant is needed: on a
uniform table, independence is disjointness of domains.
-/
import ShrincsGolfCandidate.BigRung.Grind.SearchAdaptive
import ShrincsGolfCandidate.BigRung.Skeleton.Searches

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Grind (AdaptiveInputs rejectRate SearchFails card_tables_rejecting)

/-- The untruncated factor of one retry loop with rejection probability `ρ`, at `z`:
`E[z^T] ≤ (1-ρ) z / (1 - ρ z)` for every cutoff (KT-2, `truncGeomMGF_le`). -/
noncomputable def geomFactor (ρ z : ℝ≥0∞) : ℝ≥0∞ := (1 - ρ) * z / (1 - ρ * z)

/-! ### The abstract lemma (gap (ii)) -/

namespace GrindMoment

variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] [Nonempty R]
  [SampleableType R]

omit [DecidableEq R] [Nonempty R] in
/-- Expectation under a uniform table is the normalised sum. -/
theorem expectedValue_uniformTable (f : (D → R) → ℝ≥0∞) :
    expectedValue ($ᵗ (D → R) : ProbComp (D → R)) f = (∑ g, f g) / (Fintype.card (D → R) : ℝ≥0∞) := by
  rw [expectedValue_def, tsum_fintype]
  simp_rw [probOutput_uniformSample]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

/-- The first `k` tries of a search, as a search. -/
def take {T : Finset D} {c : ℕ} (A : AdaptiveInputs (R := R) T c) (k : ℕ) (hk : k ≤ c) :
    AdaptiveInputs (R := R) T k where
  inputs g i := A.inputs g (Fin.castLE hk i)
  injective g i j h := Fin.castLE_injective hk (A.injective g h)
  mem g i := A.mem g _
  outside g g' h := by
    funext i
    exact congrFun (A.outside g g' h) _

theorem scalar_identity (rej r : ℝ≥0∞) (hr0 : r ≠ 0) (hrt : r ≠ ⊤) {c t : ℕ} (hct : c ≤ t) :
    rej ^ c * r ^ (t - c) = r ^ t * (rej / r) ^ c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hct
  rw [Nat.add_sub_cancel_left, pow_add, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
  calc rej ^ c * r ^ m = rej ^ c * r ^ m * (r ^ c * (r ^ c)⁻¹) := by
        rw [ENNReal.mul_inv_cancel (pow_ne_zero _ hr0) (pow_ne_top hrt), mul_one]
    _ = r ^ c * r ^ m * (rej ^ c * (r ^ c)⁻¹) := by ring

open Classical in
omit [DecidableEq R] [SampleableType R] in
/-- **Weighted failure count.** A weight that ignores the search domain is independent of the event
"every try is rejected". -/
theorem sum_weighted_fails {T : Finset D} {c : ℕ} (A : AdaptiveInputs (R := R) T c)
    (accept : R → Prop) [DecidablePred accept]
    (W : (D → R) → ℝ≥0∞) (hW : ∀ g g' : D → R, (∀ x, x ∉ T → g x = g' x) → W g = W g') :
    ∑ g : D → R, (if SearchFails (A.inputs g) accept g then W g else 0)
      = (∑ g : D → R, W g) * rejectRate accept ^ c := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun x : D => x ∈ T) (fun _ => R)
  let glue : ({x // x ∈ T} → R) → ({x // x ∉ T} → R) → D → R := fun gi go => e.symm (gi, go)
  have hglue_out : ∀ gi gi' go, ∀ x, x ∉ T → glue gi go x = glue gi' go x := by
    intro gi gi' go x hx; simp [glue, e, Equiv.piEquivPiSubtypeProd, hx]
  have hglue_in : ∀ gi go (x : {x // x ∈ T}), glue gi go x = gi x := by
    intro gi go x; simp [glue, e, Equiv.piEquivPiSubtypeProd, x.2]
  let gi0 : {x // x ∈ T} → R := fun _ => Classical.arbitrary R
  let pts : ({x // x ∉ T} → R) → Fin c → {x // x ∈ T} := fun go i =>
    ⟨A.inputs (glue gi0 go) i, A.mem _ i⟩
  have hpts : ∀ gi go i, A.inputs (glue gi go) i = (pts go i).1 := by
    intro gi go i
    simp only [pts]
    rw [A.outside _ _ (hglue_out gi gi0 go)]
  have hpinj : ∀ go, Function.Injective (pts go) := by
    intro go i j h
    exact A.injective _ (congrArg Subtype.val h)
  have hcT : c ≤ T.card := by
    simpa using Fintype.card_le_of_injective _ (hpinj fun _ => Classical.arbitrary R)
  let w : ({x // x ∉ T} → R) → ℝ≥0∞ := fun go => W (glue gi0 go)
  have hw : ∀ gi go, W (glue gi go) = w go := fun gi go => hW _ _ (hglue_out gi gi0 go)
  set rej : ℕ := (Finset.univ.filter fun r => ¬ accept r).card with hrej
  have hL : ∑ g : D → R, (if SearchFails (A.inputs g) accept g then W g else 0)
      = ∑ go : {x // x ∉ T} → R, w go * ((rej ^ c * Fintype.card R ^ (T.card - c) : ℕ) : ℝ≥0∞) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun go _ => ?_
    have hterm : ∀ gi : {x // x ∈ T} → R,
        (if SearchFails (A.inputs (e.symm (gi, go))) accept (e.symm (gi, go)) then W (e.symm (gi, go)) else 0)
          = w go * (if ∀ i, ¬ accept (gi (pts go i)) then 1 else 0) := by
      intro gi
      have hiff : SearchFails (A.inputs (glue gi go)) accept (glue gi go) ↔ ∀ i, ¬ accept (gi (pts go i)) := by
        unfold SearchFails
        refine forall_congr' fun i => ?_
        rw [hpts gi go i, hglue_in]
      change (if SearchFails (A.inputs (glue gi go)) accept (glue gi go) then W (glue gi go) else 0) = _
      rw [hw]
      by_cases h : ∀ i, ¬ accept (gi (pts go i))
      · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_boole]
    congr 2
    have := card_tables_rejecting (D := {x // x ∈ T}) (R := R) (pts go) (hpinj go) accept
    rw [Fintype.card_coe] at this
    exact this
  have hR : ∑ g : D → R, W g
      = ∑ go : {x // x ∉ T} → R, w go * ((Fintype.card R ^ T.card : ℕ) : ℝ≥0∞) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun go _ => ?_
    have : ∀ gi : {x // x ∈ T} → R, W (e.symm (gi, go)) = w go := fun gi => hw gi go
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  rw [hL, hR, ← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
  congr 1
  have hr0 : (Fintype.card R : ℝ≥0∞) ≠ 0 := by simp
  have hrt : (Fintype.card R : ℝ≥0∞) ≠ ⊤ := by simp
  rw [rejectRate, ← hrej]
  push_cast
  exact scalar_identity _ _ hr0 hrt hcT

/-- The first `k` tries are all rejected. -/
def RejectedPrefix {T : Finset D} {c : ℕ} (A : AdaptiveInputs (R := R) T c) (accept : R → Prop)
    (k : ℕ) (g : D → R) : Prop :=
  ∀ i : Fin c, i.val < k → ¬ accept (g (A.inputs g i))

omit [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] [Nonempty R] [SampleableType R] in
theorem rejectedPrefix_iff {T : Finset D} {c : ℕ} (A : AdaptiveInputs (R := R) T c) (accept : R → Prop)
    (k : ℕ) (hk : k ≤ c) (g : D → R) :
    RejectedPrefix A accept k g ↔ SearchFails ((take A k hk).inputs g) accept g := by
  unfold RejectedPrefix SearchFails take
  constructor
  · intro h i
    exact h (Fin.castLE hk i) i.isLt
  · intro h i hi
    exact h ⟨i.val, hi⟩

open Classical in
omit [DecidableEq R] in
/-- **Independence, in expectation form**: for a weight that ignores the search domain,
`E[W ; first k tries rejected] = E[W] ρ^k`. -/
theorem expectedValue_rejectedPrefix {T : Finset D} {c : ℕ} (A : AdaptiveInputs (R := R) T c)
    (accept : R → Prop) [DecidablePred accept]
    (W : (D → R) → ℝ≥0∞) (hW : ∀ g g' : D → R, (∀ x, x ∉ T → g x = g' x) → W g = W g')
    (k : ℕ) (hk : k ≤ c) :
    expectedValue ($ᵗ (D → R) : ProbComp (D → R))
        (fun g => if RejectedPrefix A accept k g then W g else 0)
      = expectedValue ($ᵗ (D → R) : ProbComp (D → R)) W * rejectRate accept ^ k := by
  rw [expectedValue_uniformTable, expectedValue_uniformTable]
  have h := sum_weighted_fails (take A k hk) accept W hW
  have hcongr : (∑ g : D → R, if RejectedPrefix A accept k g then W g else 0)
      = ∑ g : D → R, if SearchFails ((take A k hk).inputs g) accept g then W g else 0 := by
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hp : RejectedPrefix A accept k g
    · rw [if_pos hp, if_pos ((rejectedPrefix_iff A accept k hk g).mp hp)]
    · rw [if_neg hp, if_neg (fun h' => hp ((rejectedPrefix_iff A accept k hk g).mpr h'))]
  rw [hcongr, h, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- `z^n = 1 + (z - 1) (1 + z + ... + z^(n-1))` for `z ≥ 1`, without subtraction of unequal terms. -/
theorem pow_eq_one_add (z : ℝ≥0∞) (hz : 1 ≤ z) (n : ℕ) :
    z ^ n = 1 + (z - 1) * ∑ k ∈ Finset.range n, z ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz' : z = 1 + (z - 1) := (add_tsub_cancel_of_le hz).symm
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← ih, pow_succ]
    calc z ^ n * z = z ^ n * (1 + (z - 1)) := congrArg (z ^ n * ·) hz'
      _ = z ^ n + (z - 1) * z ^ n := by ring

/-- The scalar inequality: the truncated series is below the untruncated factor. -/
theorem one_add_geom_le (ρ z : ℝ≥0∞) (hz : 1 ≤ z) (hq : ρ * z < 1) (c : ℕ) :
    1 + (z - 1) * ∑ k ∈ Finset.range c, (ρ * z) ^ k ≤ geomFactor ρ z := by
  unfold geomFactor
  rcases eq_or_ne z ⊤ with hzt | hzt
  · subst hzt
    have hρ : ρ = 0 := by
      by_contra h
      rw [ENNReal.mul_top h] at hq
      exact absurd hq (by simp)
    subst hρ
    simp
  · set q := ρ * z with hqdef
    have hq1 : 1 - q ≠ 0 := (tsub_pos_of_lt hq).ne'
    have hqt : 1 - q ≠ ⊤ := ne_top_of_le_ne_top one_ne_top tsub_le_self
    have hS : ∑ k ∈ Finset.range c, q ^ k ≤ (1 - q)⁻¹ :=
      (ENNReal.sum_le_tsum _).trans_eq (ENNReal.tsum_geometric q)
    calc 1 + (z - 1) * ∑ k ∈ Finset.range c, q ^ k
        ≤ 1 + (z - 1) * (1 - q)⁻¹ := by gcongr
      _ = (1 - q) * (1 - q)⁻¹ + (z - 1) * (1 - q)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hq1 hqt]
      _ = ((z - 1) + (1 - q)) * (1 - q)⁻¹ := by ring
      _ = (z - q) * (1 - q)⁻¹ := by rw [tsub_add_tsub_cancel hz hq.le]
      _ = (1 - ρ) * z / (1 - q) := by
          rw [ENNReal.sub_mul (fun _ _ => hzt), one_mul, div_eq_mul_inv]

open Classical in
omit [DecidableEq R] in
/-- **A search factors out of any weight that ignores its domain** (gap (ii)). `tries` is any count that
exceeds `k` only when `k` is below the cutoff and the first `k` tries were rejected: the calls of the
search itself, or anything smaller. -/
theorem expectedValue_mul_pow_tries_le {T : Finset D} {c : ℕ} (A : AdaptiveInputs (R := R) T c)
    (accept : R → Prop) [DecidablePred accept]
    (z : ℝ≥0∞) (hz : 1 ≤ z) (hq : rejectRate accept * z < 1)
    (W : (D → R) → ℝ≥0∞) (hW : ∀ g g' : D → R, (∀ x, x ∉ T → g x = g' x) → W g = W g')
    (tries : (D → R) → ℕ)
    (htries : ∀ g k, k < tries g → k < c ∧ RejectedPrefix A accept k g) :
    expectedValue ($ᵗ (D → R) : ProbComp (D → R)) (fun g => W g * z ^ tries g) ≤
      expectedValue ($ᵗ (D → R) : ProbComp (D → R)) W * geomFactor (rejectRate accept) z := by
  set ρ := rejectRate accept with hρ
  have hpoint : ∀ g, W g * z ^ tries g ≤
      W g + ∑ k ∈ Finset.range c, (if RejectedPrefix A accept k g then W g else 0) * ((z - 1) * z ^ k) := by
    intro g
    have hle : tries g ≤ c := by
      by_contra hlt
      exact absurd (htries g c (Nat.lt_of_not_le hlt)).1 (lt_irrefl c)
    rw [pow_eq_one_add z hz (tries g), mul_add, mul_one]
    gcongr
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ k ∈ Finset.range (tries g), W g * ((z - 1) * z ^ k)
        = ∑ k ∈ Finset.range (tries g),
            (if RejectedPrefix A accept k g then W g else 0) * ((z - 1) * z ^ k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [if_pos (htries g k (Finset.mem_range.mp hk)).2]
      _ ≤ ∑ k ∈ Finset.range c,
            (if RejectedPrefix A accept k g then W g else 0) * ((z - 1) * z ^ k) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hle)
  refine (expectedValue_mono _ hpoint).trans ?_
  rw [expectedValue_add, expectedValue_finsetSum]
  have hterm : ∀ k ∈ Finset.range c,
      expectedValue ($ᵗ (D → R) : ProbComp (D → R))
          (fun g => (if RejectedPrefix A accept k g then W g else 0) * ((z - 1) * z ^ k))
        = expectedValue ($ᵗ (D → R) : ProbComp (D → R)) W * ((z - 1) * (ρ * z) ^ k) := by
    intro k hk
    rw [expectedValue_mul_const,
      expectedValue_rejectedPrefix A accept W hW k (Finset.mem_range.mp hk).le, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
  calc expectedValue ($ᵗ (D → R) : ProbComp (D → R)) W +
        expectedValue ($ᵗ (D → R) : ProbComp (D → R)) W * ((z - 1) * ∑ k ∈ Finset.range c, (ρ * z) ^ k)
      = expectedValue ($ᵗ (D → R) : ProbComp (D → R)) W *
          (1 + (z - 1) * ∑ k ∈ Finset.range c, (ρ * z) ^ k) := by ring
    _ ≤ expectedValue ($ᵗ (D → R) : ProbComp (D → R)) W * geomFactor ρ z := by
        gcongr
        exact one_add_geom_le ρ z hz hq c

end GrindMoment

/-! ### The signing budget -/

/-- `z = 2^(16/B)`, `B = 3,744,996`. -/
noncomputable def budgetBase : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / (BUDGET_SIGN : ℝ))

/-- The product of the five untruncated factors. -/
noncomputable def searchFactors : ℝ≥0∞ :=
  geomFactor digestRejectBound budgetBase * ∏ i : Fin LAYERS, geomFactor (layerRejectBound i) budgetBase

/-- **Moment of the search tries, table form** (independence of the five searches of one signing run).
Owner: PROB. -/
def TriesMoment : Prop :=
  ∀ (sk : SecretKey) (msg : Message) (D : Finset Query), oneBlockQueries ⊆ D →
    expectedValue (sampleTable D) (fun g => budgetBase ^ signTries (tableHash D g) sk msg) ≤ searchFactors

/-- **The budget inequality** `z^c0 · G_D · G_0 · G_1 · G_2 · G_3 ≤ 2^16`: fixed part 3,423,740 plus an
effective 259,819 for the searches, against 3,744,996. Owner: NUM. -/
def BudgetNumeric : Prop :=
  budgetBase ^ SIGN_FIXED_BLOCKS * searchFactors ≤ (2 : ℝ≥0∞) ^ COMPRESSION_TAIL_PARAMETER

/-- The contract's moment functional is a power of `z`. -/
theorem moment_eq_pow (n : ℕ) :
    (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / (BUDGET_SIGN : ℝ)) = budgetBase ^ n := by
  unfold budgetBase
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  ring

/-- **Signing budget, table form, from the tries moment and the numeric inequality.** -/
theorem signMomentBound_of (h1 : TriesMoment) (h2 : BudgetNumeric) : SignMomentBound := by
  intro sk msg D hD
  have hrw : (fun g : Table D => (2 : ℝ≥0∞) ^
      ((COMPRESSION_TAIL_PARAMETER : ℝ) *
        ((SIGN_FIXED_BLOCKS + signTries (tableHash D g) sk msg : ℕ) : ℝ) / (BUDGET_SIGN : ℝ))) =
      fun g => budgetBase ^ signTries (tableHash D g) sk msg * budgetBase ^ SIGN_FIXED_BLOCKS := by
    funext g
    rw [moment_eq_pow, pow_add, mul_comm]
  rw [hrw, expectedValue_mul_const]
  calc expectedValue (sampleTable D) (fun g => budgetBase ^ signTries (tableHash D g) sk msg) *
        budgetBase ^ SIGN_FIXED_BLOCKS
      ≤ searchFactors * budgetBase ^ SIGN_FIXED_BLOCKS := by
        gcongr
        exact h1 sk msg D hD
    _ = budgetBase ^ SIGN_FIXED_BLOCKS * searchFactors := mul_comm _ _
    _ ≤ _ := h2

end ShrincsGolfCandidate.BigRung.Skeleton

#print axioms ShrincsGolfCandidate.BigRung.Skeleton.signMomentBound_of
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.GrindMoment.expectedValue_mul_pow_tries_le
