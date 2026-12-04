import ShrincsGolf.Oracle
import VCVio.EvalDist.Expectation
import VCVio.EvalDist.IndepProduct
import ShrincsGolfCandidate.W3.Sec.Advance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Wave 3 CPORS+FP (`c = 2, B = 0, a = 17, k = 9`) Coverage Rate, Maclaurin, Robin-Hood & Hoeffding

Clean-room core for the locked Wave 3 `B2` (`S = 3,939 B`) FTS security proof:
1. Exact CPORS+FP `(k = 9, a = 17, c = 2, pPow = 37500 / 2^16)` coverage probability
   `cpors_coverage_rate_le`: for any bijective 256-bit `H_msg` split, the probability of
   passing PoW (`< 37500`), having 9 distinct indices, and having all `(idx_j, h_j)` covered
   by tape `t` is bounded by `density t`.
2. Maclaurin elementary-symmetric-polynomial inequality `elemSym_le_maclaurin` (via compact-simplex
   Robin-Hood pairwise averaging), giving BOTH:
   - Pointwise height-sum bound `bucketCover_le_maclaurin`
   - Exact height-expectation bound `expected_bucketCover_le` (`≤ w0 r * (3/4)^9` via
     leaf-wise independence + `p_2(m) ≤ (3/4) * m` + Maclaurin!).
3. Exact Rademacher Hoeffding tail `hoeffding_sumWeight` (`≤ exp(-8 * 9r * (z - 3/4)^2)`)
   for `r * 9` i.i.d. uniform `{1/2, 1}` chain-height weights.
-/

namespace ShrincsGolfCandidate.W3.Sec.FtsCoverage

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Sec.Advance
open scoped ENNReal BigOperators
set_option linter.constructorNameAsVariable false

/-- Position in the `H = 43` hypertree (`2^43` FTS instances). -/
abbrev Pos := BitVec 43

/-- Nine 17-bit CPORS tree leaf indices (`a = 17, k = 9, B = 0`). -/
abbrev CporsIdx := Fin 9 → BitVec 17

/-- Nine 1-bit CPORS chain heights (`c = 2`: `false` = `h=0` revealing `x_0`, `true` = `h=1` revealing `x_1`). -/
abbrev CporsH := Fin 9 → Bool

/-- One honest signing's `(position, CPORS indices, CPORS heights)` record on the signing tape. -/
abbrev DigestRow := Pos × CporsIdx × CporsH

/-- Full signing digest tape. -/
abbrev DigestTape := List DigestRow

/-- Contract lifetime `2^40`. -/
abbrev N_LIFE : Nat := 2 ^ 40

/-- Deterministic Wave 3 keygen hash count (`2^8 * 1276 + 255 = 325,631`). -/
abbrev Q_KG : Nat := 325631

/-- 16-bit PoW acceptance threshold (`37500 / 2^16`). -/
abbrev POW_THRESH : Nat := 37500

/-- PoW predicate: 16-bit field `< 37500`. -/
def powOk (v : BitVec 16) : Bool := decide (v.toNat < POW_THRESH)

/-- All 9 CPORS indices are distinct. -/
def distinctIdx (s : CporsIdx) : Prop := Function.Injective s

instance (s : CporsIdx) : Decidable (distinctIdx s) := by
  unfold distinctIdx
  infer_instance

/-- Rows of tape `t` landing at position `pos`. -/
def rowsAt (t : DigestTape) (pos : Pos) : List (CporsIdx × CporsH) :=
  (t.filter (fun r => decide (r.1 = pos))).map Prod.snd

/-- Leaf `(x, h)` is covered by a list of revealed `(idx, heights)` pairs at the same position:
either `x` was revealed at `h=0` (`false`, covering both `false` and `true`) or at `h=1` (`true`,
covering `h = true`). -/
def coveredLeaf (rows : List (CporsIdx × CporsH)) (x : BitVec 17) (h : Bool) : Prop :=
  ∃ r ∈ rows, ∃ j : Fin 9, r.1 j = x ∧ (r.2 j = false ∨ h = true)

instance (rows : List (CporsIdx × CporsH)) (x : BitVec 17) (h : Bool) :
    Decidable (coveredLeaf rows x h) := by
  unfold coveredLeaf
  infer_instance

/-- All 9 `(idx j, h j)` pairs at position `pos` are covered by tape `t`. -/
def covered (t : DigestTape) (pos : Pos) (idx : CporsIdx) (h : CporsH) : Prop :=
  ∀ j : Fin 9, coveredLeaf (rowsAt t pos) (idx j) (h j)

instance (t : DigestTape) (pos : Pos) (idx : CporsIdx) (h : CporsH) :
    Decidable (covered t pos idx h) := by
  unfold covered
  infer_instance

theorem rowsAt_subset {t₁ t₂ : DigestTape} (hsub : ∀ r ∈ t₁, r ∈ t₂) (pos : Pos) :
    ∀ u ∈ rowsAt t₁ pos, u ∈ rowsAt t₂ pos := by
  intro u hu
  simp only [rowsAt, List.mem_map, List.mem_filter, decide_eq_true_eq] at hu ⊢
  obtain ⟨r, ⟨hr, hp⟩, rfl⟩ := hu
  exact ⟨r, ⟨hsub r hr, hp⟩, rfl⟩

theorem covered_mono {t₁ t₂ : DigestTape} (hsub : ∀ r ∈ t₁, r ∈ t₂)
    {pos : Pos} {idx : CporsIdx} {h : CporsH} (hc : covered t₁ pos idx h) :
    covered t₂ pos idx h := by
  intro j
  obtain ⟨r, hr, j', hidx, hh⟩ := hc j
  exact ⟨r, rowsAt_subset hsub pos r hr, j', hidx, hh⟩

/-! ### 1. Exact Per-Leaf Coverage Weight & `e_9` -/

/-- Integer coverage weight of leaf `x` in `{0, 1, 2}`:
`2` if revealed at `h=0`, `1` if revealed only at `h=1`, `0` if not revealed. -/
def leafWeightNat (rows : List (CporsIdx × CporsH)) (x : BitVec 17) : Nat :=
  if ∃ r ∈ rows, ∃ j : Fin 9, r.1 j = x ∧ r.2 j = false then 2
  else if ∃ r ∈ rows, ∃ j : Fin 9, r.1 j = x then 1
  else 0

theorem leafWeightNat_le_two (rows : List (CporsIdx × CporsH)) (x : BitVec 17) :
    leafWeightNat rows x ≤ 2 := by
  unfold leafWeightNat
  split_ifs <;> omega

theorem leafWeightNat_mono {r₁ r₂ : List (CporsIdx × CporsH)} (hsub : ∀ u ∈ r₁, u ∈ r₂)
    (x : BitVec 17) : leafWeightNat r₁ x ≤ leafWeightNat r₂ x := by
  unfold leafWeightNat
  by_cases h1 : ∃ r ∈ r₁, ∃ j : Fin 9, r.1 j = x ∧ r.2 j = false
  · have h2 : ∃ r ∈ r₂, ∃ j : Fin 9, r.1 j = x ∧ r.2 j = false := by
      obtain ⟨r, hr, j, hx, hf⟩ := h1; exact ⟨r, hsub r hr, j, hx, hf⟩
    simp [h1, h2]
  · by_cases h3 : ∃ r ∈ r₁, ∃ j : Fin 9, r.1 j = x
    · have h4 : ∃ r ∈ r₂, ∃ j : Fin 9, r.1 j = x := by
        obtain ⟨r, hr, j, hx⟩ := h3; exact ⟨r, hsub r hr, j, hx⟩
      simp only [h1, h3, h4, ↓reduceIte]
      split_ifs <;> omega
    · simp only [h1, h3, ↓reduceIte]
      exact Nat.zero_le _

theorem card_covered_bool (rows : List (CporsIdx × CporsH)) (x : BitVec 17) :
    (Finset.univ.filter fun b : Bool => coveredLeaf rows x b).card = leafWeightNat rows x := by
  have hdec : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hdec]
  have hcard_pair : ∀ (P : Bool → Prop) [DecidablePred P],
      ({false, true} : Finset Bool).filter P =
        (if P false then {false} else ∅) ∪ (if P true then {true} else ∅) := by
    intro P _
    ext b; cases b <;> by_cases h1 : P false <;> by_cases h2 : P true <;> simp [h1, h2]
  rw [hcard_pair]
  unfold leafWeightNat
  by_cases h0 : ∃ r ∈ rows, ∃ j : Fin 9, r.1 j = x ∧ r.2 j = false
  · have hf : coveredLeaf rows x false := by
      obtain ⟨r, hr, j, hx, hf⟩ := h0; exact ⟨r, hr, j, hx, Or.inl hf⟩
    have ht : coveredLeaf rows x true := by
      obtain ⟨r, hr, j, hx, _⟩ := h0; exact ⟨r, hr, j, hx, Or.inr rfl⟩
    simp [h0, hf, ht]
  · by_cases h1 : ∃ r ∈ rows, ∃ j : Fin 9, r.1 j = x
    · have hf : ¬ coveredLeaf rows x false := by
        rintro ⟨r, hr, j, hx, h⟩
        rcases h with hf | hbad
        · exact h0 ⟨r, hr, j, hx, hf⟩
        · cases hbad
      have ht : coveredLeaf rows x true := by
        obtain ⟨r, hr, j, hx⟩ := h1; exact ⟨r, hr, j, hx, Or.inr rfl⟩
      simp [h0, h1, hf, ht]
    · have hf : ¬ coveredLeaf rows x false := by
        rintro ⟨r, hr, j, hx, _⟩; exact h1 ⟨r, hr, j, hx⟩
      have ht : ¬ coveredLeaf rows x true := by
        rintro ⟨r, hr, j, hx, _⟩; exact h1 ⟨r, hr, j, hx⟩
      simp [h0, h1, hf, ht]

/-- Real leaf weight in `{0, 1/2, 1}`. -/
noncomputable def leafWeight (rows : List (CporsIdx × CporsH)) (x : BitVec 17) : ℝ :=
  (leafWeightNat rows x : ℝ) / 2

theorem leafWeight_nonneg (rows : List (CporsIdx × CporsH)) (x : BitVec 17) :
    0 ≤ leafWeight rows x := by
  unfold leafWeight; positivity

theorem leafWeight_le_one (rows : List (CporsIdx × CporsH)) (x : BitVec 17) :
    leafWeight rows x ≤ 1 := by
  unfold leafWeight
  have h : (leafWeightNat rows x : ℝ) ≤ 2 := by exact_mod_cast leafWeightNat_le_two rows x
  linarith

theorem leafWeight_mono {r₁ r₂ : List (CporsIdx × CporsH)} (hsub : ∀ u ∈ r₁, u ∈ r₂)
    (x : BitVec 17) : leafWeight r₁ x ≤ leafWeight r₂ x := by
  unfold leafWeight
  have h : (leafWeightNat r₁ x : ℝ) ≤ leafWeightNat r₂ x := by
    exact_mod_cast leafWeightNat_mono hsub x
  linarith

/-- Elementary symmetric polynomial `e_k` of a function `w` over a finite set `U`. -/
noncomputable def elemSym {α : Type*} [DecidableEq α] (U : Finset α) (k : Nat) (w : α → ℝ) : ℝ :=
  ∑ S ∈ U.powersetCard k, ∏ x ∈ S, w x

/-- Degree-9 elementary symmetric polynomial over `BitVec 17`. -/
noncomputable def e9 (w : BitVec 17 → ℝ) : ℝ :=
  elemSym Finset.univ 9 w

/-- Exact per-position coverage probability of a fresh uniform `(idx, h)` (before PoW and `2^-43`). -/
noncomputable def bucketCover (rows : List (CporsIdx × CporsH)) : ℝ :=
  (Nat.factorial 9 : ℝ) / ((2 : ℝ) ^ 17) ^ 9 * e9 (leafWeight rows)

theorem bucketCover_nonneg (rows : List (CporsIdx × CporsH)) : 0 ≤ bucketCover rows := by
  unfold bucketCover e9 elemSym
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun x _ => leafWeight_nonneg rows x

theorem bucketCover_mono {r₁ r₂ : List (CporsIdx × CporsH)} (hsub : ∀ u ∈ r₁, u ∈ r₂) :
    bucketCover r₁ ≤ bucketCover r₂ := by
  unfold bucketCover e9 elemSym
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun S _ =>
    Finset.prod_le_prod (fun x _ => leafWeight_nonneg r₁ x) (fun x _ => leafWeight_mono hsub x)

/-- Real-valued total `H_msg` coverage rate of tape `t` (including `pPow = 37500 / 2^16` and `2^-43`). -/
noncomputable def densityReal (t : DigestTape) : ℝ :=
  (POW_THRESH : ℝ) / (2 : ℝ) ^ 16 / (2 : ℝ) ^ 43 * ∑ p : Pos, bucketCover (rowsAt t p)

theorem densityReal_nonneg (t : DigestTape) : 0 ≤ densityReal t := by
  unfold densityReal
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => bucketCover_nonneg _)

theorem densityReal_mono {t₁ t₂ : DigestTape} (hsub : ∀ r ∈ t₁, r ∈ t₂) :
    densityReal t₁ ≤ densityReal t₂ := by
  unfold densityReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun p _ => bucketCover_mono (rowsAt_subset hsub p)

/-- ENNReal coverage rate of tape `t`. -/
noncomputable def density (t : DigestTape) : ENNReal :=
  ENNReal.ofReal (densityReal t)

/-- Real-valued security threshold `2^-127 - 2^-132`. -/
noncomputable def threshReal : ℝ := ((2 : ℝ) ^ 127)⁻¹ - ((2 : ℝ) ^ 132)⁻¹

/-- Real-valued surplus above `2^-127` (after adding `advanceFee = 2^-132`). -/
noncomputable def surplusReal (t : DigestTape) : ℝ :=
  max 0 (densityReal t - threshReal)

theorem surplusReal_nonneg (t : DigestTape) : 0 ≤ surplusReal t := le_max_left _ _

theorem surplusReal_mono {t₁ t₂ : DigestTape} (hsub : ∀ r ∈ t₁, r ∈ t₂) :
    surplusReal t₁ ≤ surplusReal t₂ := by
  unfold surplusReal
  exact max_le_max_left 0 (sub_le_sub_right (densityReal_mono hsub) _)

/-- ENNReal surplus above `2^-127`. -/
noncomputable def surplus (t : DigestTape) : ENNReal :=
  ENNReal.ofReal (surplusReal t)

theorem density_add_advance_le (t : DigestTape) :
    density t + advanceFee ≤ ((2 : ENNReal) ^ 127)⁻¹ + surplus t := by
  have h127 : ((2 : ENNReal) ^ 127)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ 127)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_num
  have h132 : advanceFee = ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹) := by
    unfold advanceFee
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_num
  rw [density, surplus, h127, h132,
    ← ENNReal.ofReal_add (densityReal_nonneg t) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (surplusReal_nonneg t)]
  apply ENNReal.ofReal_le_ofReal
  unfold surplusReal threshReal
  linarith [le_max_right (0 : ℝ) (densityReal t - (((2 : ℝ) ^ 127)⁻¹ - ((2 : ℝ) ^ 132)⁻¹))]

/-! ### 2. Exact Counting of Covered `(pow, pos, idx, h, rest)` Tuples -/

private theorem card_powOk :
    (Finset.univ.filter fun v : BitVec 16 => powOk v = true).card = POW_THRESH := by
  have hbij : (Finset.univ.filter fun v : BitVec 16 => powOk v = true) =
      (Finset.range POW_THRESH).image (fun n => BitVec.ofNat 16 n) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, powOk, decide_eq_true_eq,
      Finset.mem_image, Finset.mem_range]
    constructor
    · intro hv
      refine ⟨v.toNat, hv, BitVec.eq_of_toNat_eq ?_⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]
    · rintro ⟨n, hn, rfl⟩
      rw [BitVec.toNat_ofNat]
      have hlt : n < 2 ^ 16 := lt_trans hn (by decide)
      rwa [Nat.mod_eq_of_lt hlt]
  rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have ha' : a < 2 ^ 16 := lt_trans ha (by decide)
  have hb' : b < 2 ^ 16 := lt_trans hb (by decide)
  have h := congrArg BitVec.toNat hab
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h
  exact h

private theorem card_covered_h_at_idx (rows : List (CporsIdx × CporsH)) (idx : CporsIdx) :
    (Finset.univ.filter fun h : CporsH => ∀ j : Fin 9, coveredLeaf rows (idx j) (h j)).card =
      ∏ j : Fin 9, leafWeightNat rows (idx j) := by
  have hset : (Finset.univ.filter fun h : CporsH => ∀ j : Fin 9, coveredLeaf rows (idx j) (h j)) =
      Fintype.piFinset (fun j : Fin 9 => Finset.univ.filter fun b : Bool => coveredLeaf rows (idx j) b) := by
    ext h
    simp [Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun j _ => card_covered_bool rows (idx j)

private theorem sum_inj_prod_eq_fact_mul_powersetCard {α : Type*} [DecidableEq α] [Fintype α]
    (k : Nat) (f : α → Nat) :
    ∑ idx ∈ (Finset.univ.filter fun idx : Fin k → α => Function.Injective idx), ∏ j : Fin k, f (idx j) =
      Nat.factorial k * ∑ S ∈ (Finset.univ : Finset α).powersetCard k, ∏ x ∈ S, f x := by
  have hfiber : ∀ idx ∈ (Finset.univ.filter fun idx : Fin k → α => Function.Injective idx),
      Finset.univ.image idx ∈ (Finset.univ : Finset α).powersetCard k := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hidx, Finset.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hfiber, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  have hconst : ∀ idx ∈ (Finset.univ.filter fun idx : Fin k → α => Function.Injective idx).filter
      (fun idx => Finset.univ.image idx = S), ∏ j : Fin k, f (idx j) = ∏ x ∈ S, f x := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    rw [← hidx.2, Finset.prod_image (fun a _ b _ hab => hidx.1 hab)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  have hbij : ((Finset.univ.filter fun idx : Fin k → α => Function.Injective idx).filter
      (fun idx => Finset.univ.image idx = S)).card = Fintype.card (Fin k ≃ S) := by
    refine Finset.card_bij (fun idx hidx =>
      Equiv.ofBijective (fun j => ⟨idx j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        rw [← hidx.2]; exact Finset.mem_image_of_mem idx (Finset.mem_univ j)⟩)
        ⟨fun a b hab => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
          exact hidx.1 (Subtype.ext_iff.mp hab),
         fun ⟨y, hy⟩ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
          rw [← hidx.2, Finset.mem_image] at hy
          obtain ⟨j, _, hj⟩ := hy
          exact ⟨j, Subtype.ext hj⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => by
        funext j
        have h1 : (Equiv.ofBijective (fun j => (⟨a j, _⟩ : S)) _) j =
            (Equiv.ofBijective (fun j => (⟨b j, _⟩ : S)) _) j := congrArg (fun e => e j) hab
        exact congrArg Subtype.val h1)
      (fun e _ => ⟨fun j => (e j).1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun a b hab => e.injective (Subtype.ext hab), ?_⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩; exact (e j).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩,
        by ext j; rfl⟩)
  rw [hbij]
  have heq_card : Fintype.card (Fin k ≃ S) = Fintype.card (Equiv.Perm (Fin k)) :=
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k))
      (Fintype.equivFinOfCardEq (by simp [hS.2])))
  rw [heq_card, Fintype.card_perm, Fintype.card_fin]

private theorem card_covered_at_pos (t : DigestTape) (pos : Pos) :
    ((Finset.univ : Finset (CporsIdx × CporsH)).filter
        fun p => distinctIdx p.1 ∧ covered t pos p.1 p.2).card =
      Nat.factorial 9 *
        ∑ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9, ∏ x ∈ S, leafWeightNat (rowsAt t pos) x := by
  have hsplit : ((Finset.univ : Finset (CporsIdx × CporsH)).filter
      fun p => distinctIdx p.1 ∧ covered t pos p.1 p.2).card =
      ∑ idx ∈ (Finset.univ.filter fun idx : CporsIdx => distinctIdx idx),
        (Finset.univ.filter fun h : CporsH => covered t pos idx h).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
      (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢; exact hp)
      (fun a _ b _ hab => by cases a; cases b; cases hab; rfl)
      (fun s hs => by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨(s.1, s.2), by simp [hs], rfl⟩)
  rw [hsplit]
  have hinner : ∀ idx ∈ (Finset.univ.filter fun idx : CporsIdx => distinctIdx idx),
      (Finset.univ.filter fun h : CporsH => covered t pos idx h).card =
        ∏ j : Fin 9, leafWeightNat (rowsAt t pos) (idx j) :=
    fun idx _ => card_covered_h_at_idx (rowsAt t pos) idx
  rw [Finset.sum_congr rfl hinner]
  exact sum_inj_prod_eq_fact_mul_powersetCard 9 (leafWeightNat (rowsAt t pos))

private theorem card_bitvec_eq (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by simp

/-- **Exact Wave 3 CPORS+FP `H_msg` coverage probability bound.** -/
theorem cpors_coverage_rate_le
    (split : BitVec 256 ≃ Pos × BitVec 16 × CporsIdx × CporsH × BitVec 35) (t : DigestTape) :
    Pr[fun y : BitVec 256 =>
        let (pos, pv, idx, h, _) := split y
        powOk pv = true ∧ distinctIdx idx ∧ covered t pos idx h |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ density t := by
  let T := Pos × BitVec 16 × CporsIdx × CporsH × BitVec 35
  let P : T → Prop := fun z =>
    powOk z.2.1 = true ∧ distinctIdx z.2.2.1 ∧ covered t z.1 z.2.2.1 z.2.2.2.1
  have hpush : Pr[fun y : BitVec 256 => P (split y) | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      Pr[P | ($ᵗ T : ProbComp T)] := by
    change Pr[P ∘ split | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = _
    rw [← probEvent_map ($ᵗ BitVec 256) split P, probEvent_def,
      evalSPMF_map_bijective_uniform_cross (α := BitVec 256) split split.bijective, ← probEvent_def]
  change Pr[fun y : BitVec 256 => P (split y) | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ density t
  rw [hpush, probEvent_eq_tsum_ite, tsum_fintype]
  have hcard_tot : Fintype.card T = 2 ^ 256 := by
    simp only [T, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_fin,
      card_bitvec_eq, Fintype.card_bool]
    norm_num
  have hterm : ∀ z : T, (if P z then Pr[= z | ($ᵗ T : ProbComp T)] else 0) =
      if P z then ((2 : ENNReal) ^ 256)⁻¹ else 0 := by
    intro z
    by_cases hz : P z
    · rw [if_pos hz, if_pos hz, probOutput_uniformSample, hcard_tot, Nat.cast_pow, Nat.cast_ofNat]
    · rw [if_neg hz, if_neg hz]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hcard_P : (Finset.univ.filter P).card =
      POW_THRESH * 2 ^ 35 *
        ∑ pos : Pos,
          Nat.factorial 9 *
            ∑ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9,
              ∏ x ∈ S, leafWeightNat (rowsAt t pos) x := by
    let goodPow := Finset.univ.filter fun v : BitVec 16 => powOk v = true
    let goodPos := fun pos : Pos =>
      (Finset.univ : Finset (CporsIdx × CporsH)).filter
        fun p => distinctIdx p.1 ∧ covered t pos p.1 p.2
    have hbij : (Finset.univ.filter P).card =
        (goodPow ×ˢ (Finset.univ : Finset (BitVec 35)) ×ˢ
          (Finset.univ.sigma goodPos)).card := by
      refine Finset.card_bij
        (fun z _ => (z.2.1, z.2.2.2.2, ⟨z.1, (z.2.2.1, z.2.2.2.1)⟩))
        (fun z hz => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hz
          simp only [Finset.mem_product, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and, goodPow, goodPos]
          exact ⟨hz.1, hz.2⟩)
        (fun a _ b _ hab => by
          rcases a with ⟨a1, a2, a3, a4, a5⟩
          rcases b with ⟨b1, b2, b3, b4, b5⟩
          simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at hab
          rcases hab with ⟨rfl, rfl, rfl, hpair⟩
          cases eq_of_heq hpair
          rfl)
        (fun w hw => by
          rcases w with ⟨pv, rest, ⟨pos, idx, h⟩⟩
          simp only [Finset.mem_product, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and, goodPow, goodPos] at hw
          exact ⟨(pos, pv, idx, h, rest), by simp [P, hw], rfl⟩)
    rw [hbij, Finset.card_product, Finset.card_product, card_powOk, Finset.card_univ,
      card_bitvec_eq, Finset.card_sigma]
    rw [← mul_assoc]
    exact congrArg (POW_THRESH * 2 ^ 35 * ·) (Finset.sum_congr rfl fun pos _ => card_covered_at_pos t pos)
  have hreal_eq : ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ 256 = densityReal t := by
    rw [hcard_P]
    unfold densityReal bucketCover e9 elemSym leafWeight
    have hprod_div : ∀ (rows : List (CporsIdx × CporsH)) (S : Finset (BitVec 17)),
        S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9 →
        ∏ x ∈ S, ((leafWeightNat rows x : ℝ) / 2) =
          (∏ x ∈ S, (leafWeightNat rows x : ℝ)) / (2 : ℝ) ^ 9 := by
      intro rows S hS
      rw [Finset.mem_powersetCard] at hS
      rw [Finset.prod_div_distrib, Finset.prod_const, hS.2]
    have hsum_pos : ∀ pos : Pos,
        ∑ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9,
          ∏ x ∈ S, ((leafWeightNat (rowsAt t pos) x : ℝ) / 2) =
        (∑ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9,
          ∏ x ∈ S, (leafWeightNat (rowsAt t pos) x : ℝ)) / (2 : ℝ) ^ 9 := by
      intro pos
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun S hS => hprod_div _ S hS
    simp_rw [hsum_pos]
    set Ssum : ℝ := ∑ pos : Pos, (Nat.factorial 9 : ℝ) *
      ∑ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9,
        ∏ x ∈ S, (leafWeightNat (rowsAt t pos) x : ℝ)
    have hL : ((POW_THRESH * 2 ^ 35 *
        ∑ pos : Pos, Nat.factorial 9 *
          ∑ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9,
            ∏ x ∈ S, leafWeightNat (rowsAt t pos) x : Nat) : ℝ) =
        (POW_THRESH : ℝ) * (2 : ℝ) ^ 35 * Ssum := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_prod, Ssum]
    have hR : ∑ pos : Pos, (Nat.factorial 9 : ℝ) / ((2 : ℝ) ^ 17) ^ 9 *
        ((∑ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9,
          ∏ x ∈ S, (leafWeightNat (rowsAt t pos) x : ℝ)) / (2 : ℝ) ^ 9) =
        Ssum / (((2 : ℝ) ^ 17) ^ 9 * (2 : ℝ) ^ 9) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro pos _
      ring
    rw [hL, hR]
    ring
  have henn : ((Finset.univ.filter P).card : ENNReal) * ((2 : ENNReal) ^ 256)⁻¹ = density t := by
    rw [density, ← hreal_eq, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]
  exact le_of_eq henn

/-! ### 3. Maclaurin Elementary Symmetric Polynomial Inequality (`elemSym_le_maclaurin`) -/

private theorem elemSym_subset_eq {α : Type*} [DecidableEq α] {U V : Finset α}
    (hUV : U ⊆ V) (k : Nat) (w : α → ℝ) (hzero : ∀ x ∈ V, x ∉ U → w x = 0) :
    elemSym V k w = elemSym U k w := by
  unfold elemSym
  symm
  apply Finset.sum_subset (Finset.powersetCard_mono hUV)
  intro S hSV hSU
  rw [Finset.mem_powersetCard] at hSV hSU
  have hex : ∃ x ∈ S, x ∉ U := by
    by_contra hall
    push Not at hall
    exact hSU ⟨hall, hSV.2⟩
  obtain ⟨x, hxS, hxU⟩ := hex
  exact Finset.prod_eq_zero hxS (hzero x (hSV.1 hxS) hxU)

private theorem elemSym_split_pair {M : Nat} (k : Nat) (w : Fin M → ℝ) {a b : Fin M} (hab : a ≠ b) :
    let rest := (Finset.univ : Finset (Fin M)).erase a |>.erase b
    elemSym Finset.univ k w =
      elemSym rest k w +
      (if k ≥ 1 then (w a + w b) * elemSym rest (k - 1) w else 0) +
      (if k ≥ 2 then (w a * w b) * elemSym rest (k - 2) w else 0) := by
  intro rest
  let U := (Finset.univ : Finset (Fin M)).powersetCard k
  let P00 := U.filter fun S => a ∉ S ∧ b ∉ S
  let P10 := U.filter fun S => a ∈ S ∧ b ∉ S
  let P01 := U.filter fun S => a ∉ S ∧ b ∈ S
  let P11 := U.filter fun S => a ∈ S ∧ b ∈ S
  have hpart : U = P00 ∪ P10 ∪ P01 ∪ P11 := by
    ext S; simp only [P00, P10, P01, P11, Finset.mem_union, Finset.mem_filter]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> tauto
  have hd01 : Disjoint P00 P10 := Finset.disjoint_filter.mpr fun S _ h1 h2 => h1.1 h2.1
  have hd02 : Disjoint (P00 ∪ P10) P01 := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun S _ h1 h2 => h1.2 h2.2,
     Finset.disjoint_filter.mpr fun S _ h1 h2 => h2.1 h1.1⟩
  have hd03 : Disjoint (P00 ∪ P10 ∪ P01) P11 := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun S _ h1 h2 => h1.1 h2.1,
       Finset.disjoint_filter.mpr fun S _ h1 h2 => h1.2 h2.2⟩,
     Finset.disjoint_filter.mpr fun S _ h1 h2 => h1.1 h2.1⟩
  unfold elemSym
  rw [show (Finset.univ : Finset (Fin M)).powersetCard k = U from rfl, hpart,
    Finset.sum_union hd03, Finset.sum_union hd02, Finset.sum_union hd01]
  have h00 : P00 = rest.powersetCard k := by
    ext S
    simp only [P00, U, rest, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨_, hcard⟩, ha, hb⟩
      exact ⟨fun x hx => ⟨fun hxb => hb (hxb ▸ hx), fun hxa => ha (hxa ▸ hx)⟩, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨fun _ _ => trivial, hcard⟩, fun ha => (hsub ha).2 rfl, fun hb => (hsub hb).1 rfl⟩
  have hsum00 : ∑ S ∈ P00, ∏ x ∈ S, w x = elemSym rest k w := by rw [h00]; rfl
  have hsum10 : ∑ S ∈ P10, ∏ x ∈ S, w x =
      if k ≥ 1 then w a * elemSym rest (k - 1) w else 0 := by
    split_ifs with hk
    · unfold elemSym
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S.erase a) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [P10, U, Finset.mem_filter, Finset.mem_powersetCard] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, by rw [Finset.card_erase_of_mem hS.2.1, hS.1.2]⟩
        simp only [Finset.mem_erase] at hx
        simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun hxb => hS.2.2 (hxb ▸ hx.2), hx.1⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [P10, Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have haT : a ∉ T := fun h => by
          have := hT.1 h; simp only [rest, Finset.mem_erase] at this; exact this.2.1 rfl
        have hbT : b ∉ T := fun h => by
          have := hT.1 h; simp only [rest, Finset.mem_erase] at this; exact this.1 rfl
        refine ⟨insert a T, ?_, Finset.erase_insert haT⟩
        simp only [P10, U, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
          true_or, true_and]
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem haT, hT.2]; omega⟩,
          fun hb => by rcases hb with hba | hbT'; exact hab hba.symm; exact hbT hbT'⟩
      · intro S hS
        simp only [P10, Finset.mem_filter] at hS
        rw [← Finset.mul_prod_erase S w hS.2.1]
    · have hemp : P10 = ∅ := by
        ext S; simp only [P10, U, Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 ha _
        have : 1 ≤ S.card := Finset.one_le_card.mpr ⟨a, ha⟩
        omega
      rw [hemp, Finset.sum_empty]
  have hsum01 : ∑ S ∈ P01, ∏ x ∈ S, w x =
      if k ≥ 1 then w b * elemSym rest (k - 1) w else 0 := by
    split_ifs with hk
    · unfold elemSym
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S.erase b) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [P01, U, Finset.mem_filter, Finset.mem_powersetCard] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, by rw [Finset.card_erase_of_mem hS.2.2, hS.1.2]⟩
        simp only [Finset.mem_erase] at hx
        simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨hx.1, fun hxa => hS.2.1 (hxa ▸ hx.2)⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [P01, Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2.2, ← Finset.insert_erase hS₂.2.2, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have haT : a ∉ T := fun h => by
          have := hT.1 h; simp only [rest, Finset.mem_erase] at this; exact this.2.1 rfl
        have hbT : b ∉ T := fun h => by
          have := hT.1 h; simp only [rest, Finset.mem_erase] at this; exact this.1 rfl
        refine ⟨insert b T, ?_, Finset.erase_insert hbT⟩
        simp only [P01, U, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
          true_or, and_true]
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hbT, hT.2]; omega⟩,
          fun ha => by rcases ha with hab' | haT'; exact hab hab'; exact haT haT'⟩
      · intro S hS
        simp only [P01, Finset.mem_filter] at hS
        rw [← Finset.mul_prod_erase S w hS.2.2]
    · have hemp : P01 = ∅ := by
        ext S; simp only [P01, U, Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 _ hb
        have : 1 ≤ S.card := Finset.one_le_card.mpr ⟨b, hb⟩
        omega
      rw [hemp, Finset.sum_empty]
  have hsum11 : ∑ S ∈ P11, ∏ x ∈ S, w x =
      if k ≥ 2 then (w a * w b) * elemSym rest (k - 2) w else 0 := by
    split_ifs with hk
    · unfold elemSym
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => (S.erase a).erase b) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [P11, U, Finset.mem_filter, Finset.mem_powersetCard] at hS
        have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hS.2.2⟩
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, by
          rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem hS.2.1, hS.1.2]; omega⟩
        simp only [Finset.mem_erase] at hx
        simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨hx.1, hx.2.1⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [P11, Finset.mem_filter] at hS₁ hS₂
        have hb₁ : b ∈ S₁.erase a := Finset.mem_erase.mpr ⟨hab.symm, hS₁.2.2⟩
        have hb₂ : b ∈ S₂.erase a := Finset.mem_erase.mpr ⟨hab.symm, hS₂.2.2⟩
        have h1 : S₁.erase a = S₂.erase a := by
          rw [← Finset.insert_erase hb₁, ← Finset.insert_erase hb₂, heq]
        rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, h1]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have haT : a ∉ T := fun h => by
          have := hT.1 h; simp only [rest, Finset.mem_erase] at this; exact this.2.1 rfl
        have hbT : b ∉ T := fun h => by
          have := hT.1 h; simp only [rest, Finset.mem_erase] at this; exact this.1 rfl
        have ha_ins : a ∉ insert b T := by simp [hab, haT]
        refine ⟨insert a (insert b T), ?_, by
          rw [Finset.erase_insert ha_ins, Finset.erase_insert hbT]⟩
        simp only [P11, U, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
          true_or, or_true, and_true]
        exact ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hbT, hT.2]; omega⟩
      · intro S hS
        simp only [P11, Finset.mem_filter] at hS
        have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hS.2.2⟩
        rw [← Finset.mul_prod_erase S w hS.2.1, ← Finset.mul_prod_erase (S.erase a) w hb', mul_assoc]
    · have hemp : P11 = ∅ := by
        ext S; simp only [P11, U, Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 ha hb
        have h2 : ({a, b} : Finset (Fin M)) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card h2
        rw [Finset.card_pair hab] at hc
        omega
      rw [hemp, Finset.sum_empty]
  rw [hsum00, hsum10, hsum01, hsum11]
  split_ifs <;> simp only [elemSym] <;> ring

private theorem elemSym_avg_ge {M : Nat} (k : Nat) (w : Fin M → ℝ) (hw : ∀ i, 0 ≤ w i)
    {a b : Fin M} (hab : a ≠ b) :
    let avg := (w a + w b) / 2
    let w' : Fin M → ℝ := fun i => if i = a ∨ i = b then avg else w i
    elemSym Finset.univ k w ≤ elemSym Finset.univ k w' := by
  intro avg w'
  rw [elemSym_split_pair k w hab, elemSym_split_pair k w' hab]
  have hrest : ∀ m, elemSym (((Finset.univ : Finset (Fin M)).erase a).erase b) m w' =
      elemSym (((Finset.univ : Finset (Fin M)).erase a).erase b) m w := by
    intro m
    unfold elemSym
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    apply Finset.prod_congr rfl
    intro x hx
    have hx' := hS.1 hx
    simp only [Finset.mem_erase] at hx'
    simp [w', hx'.1, hx'.2.1]
  have hwa : w' a = avg := by simp [w']
  have hwb : w' b = avg := by simp [w']
  have hsum_eq : w' a + w' b = w a + w b := by rw [hwa, hwb]; unfold avg; ring
  have hprod_le : w a * w b ≤ w' a * w' b := by
    rw [hwa, hwb]; unfold avg; nlinarith [sq_nonneg (w a - w b)]
  have hnn2 : 0 ≤ elemSym (((Finset.univ : Finset (Fin M)).erase a).erase b) (k - 2) w := by
    unfold elemSym
    exact Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun x _ => hw x
  simp only [hrest, hsum_eq]
  apply add_le_add le_rfl
  split_ifs
  · exact mul_le_mul_of_nonneg_right hprod_le hnn2
  · exact le_rfl

/-- **Maclaurin's inequality on `Fin M`:**
For any `w : Fin M → ℝ` with `w i ≥ 0`, `e_k(w) ≤ C(M, k) * ((∑ w) / M)^k`. -/
theorem elemSym_fin_le_maclaurin {M : Nat} (hM : 0 < M) (k : Nat) (w : Fin M → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    elemSym Finset.univ k w ≤
      (Nat.choose M k : ℝ) * ((∑ i : Fin M, w i) / (M : ℝ)) ^ k := by
  set S := ∑ i : Fin M, w i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hw i
  let Δ : Set (Fin M → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ (∑ i : Fin M, v i) = S}
  have hΔ_compact : IsCompact Δ := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin M => Set.Icc (0 : ℝ) S) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : Δ ⊆ Set.pi Set.univ fun _ : Fin M => Set.Icc (0 : ℝ) S := by
      intro v ⟨hv, hsum⟩ i _
      refine ⟨hv i, ?_⟩
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
    have hclosed : IsClosed Δ := by
      have hc1 : IsClosed {v : Fin M → ℝ | ∀ i, 0 ≤ v i} := by
        rw [show {v : Fin M → ℝ | ∀ i, 0 ≤ v i} = ⋂ i : Fin M, {v | 0 ≤ v i} by ext; simp]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have hc2 : IsClosed {v : Fin M → ℝ | (∑ i : Fin M, v i) = S} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact hc1.inter hc2
    exact hbox.of_isClosed_subset hclosed hsub
  have hwΔ : w ∈ Δ := ⟨hw, rfl⟩
  have hne : Δ.Nonempty := ⟨w, hwΔ⟩
  have hcont_e : Continuous (fun v : Fin M → ℝ => elemSym Finset.univ k v) := by
    unfold elemSym
    exact continuous_finsetSum _ fun s _ => continuous_finsetProd _ fun i _ => continuous_apply i
  have hconst_val : elemSym Finset.univ k (fun _ : Fin M => S / (M : ℝ)) =
      (Nat.choose M k : ℝ) * (S / (M : ℝ)) ^ k := by
    unfold elemSym
    simp only [Finset.prod_const]
    have hcard : ((Finset.univ : Finset (Fin M)).powersetCard k).card = Nat.choose M k := by
      simp
    have hpow : ∀ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        (S / (M : ℝ)) ^ s.card = (S / (M : ℝ)) ^ k := by
      intro s hs; rw [(Finset.mem_powersetCard.mp hs).2]
    rw [Finset.sum_congr rfl hpow, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [← hconst_val]
  have heps : ∀ ε : ℝ, 0 < ε →
      elemSym Finset.univ k w - ε * ∑ i : Fin M, (w i) ^ 2 ≤
        elemSym Finset.univ k (fun _ : Fin M => S / (M : ℝ)) := by
    intro ε hε
    let g : (Fin M → ℝ) → ℝ := fun v => elemSym Finset.univ k v - ε * ∑ i : Fin M, (v i) ^ 2
    have hcont_g : Continuous g :=
      hcont_e.sub (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2))
    obtain ⟨v, hvΔ, hvmax⟩ := hΔ_compact.exists_isMaxOn hne hcont_g.continuousOn
    have hv_const : ∀ a b : Fin M, v a = v b := by
      by_contra hne_ab
      push Not at hne_ab
      obtain ⟨a, b, hne_v⟩ := hne_ab
      have hab : a ≠ b := fun h => hne_v (h ▸ rfl)
      let avg := (v a + v b) / 2
      let v' : Fin M → ℝ := fun i => if i = a ∨ i = b then avg else v i
      have hv'Δ : v' ∈ Δ := by
        refine ⟨fun i => ?_, ?_⟩
        · simp only [v']
          split_ifs
          · unfold avg; linarith [hvΔ.1 a, hvΔ.1 b]
          · exact hvΔ.1 i
        · have hsum_diff : (∑ i : Fin M, v' i) - (∑ i : Fin M, v i) = 0 := by
            rw [← Finset.sum_sub_distrib]
            have hzero : ∀ i ∈ Finset.univ, i ≠ a → i ≠ b → v' i - v i = 0 := by
              intro i _ hia hib; simp [v', hia, hib]
            rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin M)))
              (fun i hi hni => by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
                exact hzero i hi hni.1 hni.2)]
            rw [Finset.sum_pair hab]
            simp only [v', true_or, or_true, ↓reduceIte, avg]
            ring
          linarith [hvΔ.2]
      have he_le : elemSym Finset.univ k v ≤ elemSym Finset.univ k v' :=
        elemSym_avg_ge k v hvΔ.1 hab
      have hsq_lt : ∑ i : Fin M, (v' i) ^ 2 < ∑ i : Fin M, (v i) ^ 2 := by
        have hdiff : (∑ i : Fin M, (v i) ^ 2) - (∑ i : Fin M, (v' i) ^ 2) = (v a - v b) ^ 2 / 2 := by
          rw [← Finset.sum_sub_distrib]
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin M)))
            (fun i _ hni => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
              simp [v', hni.1, hni.2])]
          rw [Finset.sum_pair hab]
          simp only [v', true_or, or_true, ↓reduceIte, avg]
          ring
        have hpos : 0 < (v a - v b) ^ 2 / 2 := by
          have : v a - v b ≠ 0 := sub_ne_zero.mpr hne_v
          positivity
        linarith
      have hgv_lt : g v < g v' := by
        unfold g
        nlinarith
      exact not_lt_of_ge (hvmax hv'Δ) hgv_lt
    have hv_eq : v = fun _ : Fin M => S / (M : ℝ) := by
      funext i
      have hsum : (∑ j : Fin M, v j) = (M : ℝ) * v i := by
        calc ∑ j : Fin M, v j = ∑ _j : Fin M, v i :=
              Finset.sum_congr rfl fun j _ => hv_const j i
          _ = (M : ℝ) * v i := by simp
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      have := hvΔ.2
      rw [hsum] at this
      field_simp [hM_ne]
      linarith
    have hgw : g w ≤ g v := hvmax hwΔ
    rw [hv_eq] at hgw
    have hsq_nn : 0 ≤ ε * ∑ _i : Fin M, (S / (M : ℝ)) ^ 2 := by positivity
    dsimp only [g] at hgw
    linarith
  by_contra hlt
  push Not at hlt
  set gap := elemSym Finset.univ k w - elemSym Finset.univ k (fun _ : Fin M => S / (M : ℝ)) with hgap_def
  have hgap : 0 < gap := sub_pos.mpr hlt
  set Q := ∑ i : Fin M, (w i) ^ 2 + 1
  have hQ : 0 < Q := by positivity
  have h := heps (gap / (2 * Q)) (by positivity)
  have hle : ∑ i : Fin M, (w i) ^ 2 ≤ Q := by linarith
  have hmul : gap / (2 * Q) * ∑ i : Fin M, (w i) ^ 2 ≤ gap / 2 := by
    calc gap / (2 * Q) * ∑ i : Fin M, (w i) ^ 2
        ≤ gap / (2 * Q) * Q := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = gap / 2 := by field_simp
  linarith [hgap_def]

/-- **General Maclaurin's inequality on a `Finset U` with `U.card ≤ M`:**
`elemSym U k w ≤ C(M, k) * ((∑ x ∈ U, w x) / M)^k`. -/
theorem elemSym_le_maclaurin {α : Type*} [DecidableEq α] {U : Finset α} {M : Nat}
    (hUM : U.card ≤ M) (hM : 0 < M) (k : Nat) (w : α → ℝ) (hw : ∀ x ∈ U, 0 ≤ w x) :
    elemSym U k w ≤ (Nat.choose M k : ℝ) * ((∑ x ∈ U, w x) / (M : ℝ)) ^ k := by
  let e : U ≃ Fin U.card := U.equivFin
  let pad : Fin M → ℝ := fun i =>
    if hi : i.1 < U.card then w (e.symm ⟨i.1, hi⟩).1 else 0
  have hpad_nn : ∀ i, 0 ≤ pad i := by
    intro i; unfold pad; split_ifs with hi
    · exact hw _ (e.symm ⟨i.1, hi⟩).2
    · exact le_rfl
  let imgU : Finset (Fin M) := Finset.univ.filter fun i : Fin M => i.1 < U.card
  let toU : imgU → α := fun i => (e.symm ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩).1
  have htoU_inj : Function.Injective toU := by
    intro a b hab
    have h1 := e.symm.injective (Subtype.ext hab)
    exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h1))
  have hsum_eq : ∑ i : Fin M, pad i = ∑ x ∈ U, w x := by
    rw [← Finset.sum_subset (Finset.subset_univ imgU) (fun i _ hi => by
      simp only [imgU, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [pad, hi])]
    refine Finset.sum_bij (fun i hi => (e.symm ⟨i.1, (Finset.mem_filter.mp hi).2⟩).1)
      (fun i hi => (e.symm ⟨i.1, (Finset.mem_filter.mp hi).2⟩).2)
      (fun a ha b hb hab => by
        have h1 := e.symm.injective (Subtype.ext hab)
        exact Fin.ext (by simpa using congrArg Fin.val h1))
      (fun x hx => by
        let j := e ⟨x, hx⟩
        refine ⟨⟨j.1, lt_of_lt_of_le j.2 hUM⟩, by simp [imgU, j.2], ?_⟩
        simp [j])
      (fun i hi => by
        have hlt : i.1 < U.card := (Finset.mem_filter.mp hi).2
        simp [pad, hlt])
  have helem_eq : elemSym Finset.univ k pad = elemSym U k w := by
    rw [elemSym_subset_eq (Finset.subset_univ imgU) k pad (fun i _ hi => by
      simp only [imgU, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [pad, hi])]
    -- Use equiv between imgU and U via Fin.castLE
    let eqv : imgU ≃ U :=
      { toFun := fun i => e.symm ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun x => ⟨⟨(e x).1, lt_of_lt_of_le (e x).2 hUM⟩, by simp [imgU, (e x).2]⟩
        left_inv := fun ⟨⟨i, hiM⟩, hi⟩ => by
          ext; simp
        right_inv := fun x => by simp }
    unfold elemSym
    refine Finset.sum_bij
      (fun S hS => S.attach.image fun j => (eqv ⟨j.1, (Finset.mem_powersetCard.mp hS).1 j.2⟩).1)
      ?_ ?_ ?_ ?_
    · intro S hS
      have hS' := Finset.mem_powersetCard.mp hS
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        exact (eqv _).2
      · rw [Finset.card_image_of_injective, Finset.card_attach, hS'.2]
        intro a b hab
        have h1 := eqv.injective (Subtype.ext hab)
        exact Subtype.ext (congrArg (fun z : imgU => z.1) h1)
    · intro S₁ hS₁ S₂ hS₂ heq
      have hS₁' := Finset.mem_powersetCard.mp hS₁
      have hS₂' := Finset.mem_powersetCard.mp hS₂
      ext i
      constructor
      · intro hi
        have hmem : (eqv ⟨i, hS₁'.1 hi⟩).1 ∈
            S₁.attach.image fun j => (eqv ⟨j.1, hS₁'.1 j.2⟩).1 :=
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
        rw [heq] at hmem
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
        obtain ⟨j, hj, hj_eq⟩ := hmem
        have h1 := eqv.injective (Subtype.ext hj_eq)
        have hji : j = i := congrArg Subtype.val h1
        exact hji ▸ hj
      · intro hi
        have hmem : (eqv ⟨i, hS₂'.1 hi⟩).1 ∈
            S₂.attach.image fun j => (eqv ⟨j.1, hS₂'.1 j.2⟩).1 :=
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
        rw [← heq] at hmem
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
        obtain ⟨j, hj, hj_eq⟩ := hmem
        have h1 := eqv.injective (Subtype.ext hj_eq)
        have hji : j = i := congrArg Subtype.val h1
        exact hji ▸ hj
    · intro T hT
      have hT' := Finset.mem_powersetCard.mp hT
      let S : Finset (Fin M) := T.attach.image fun x => (eqv.symm ⟨x.1, hT'.1 x.2⟩).1
      have hS : S ∈ imgU.powersetCard k := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun i hi => ?_, ?_⟩
        · simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hi
          obtain ⟨x, hx, rfl⟩ := hi
          exact (eqv.symm _).2
        · rw [Finset.card_image_of_injective, Finset.card_attach, hT'.2]
          intro a b hab
          have h1 := eqv.symm.injective (Subtype.ext hab)
          exact Subtype.ext (congrArg (fun z : U => z.1) h1)
      refine ⟨S, hS, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hi
        obtain ⟨y, hy, rfl⟩ := hi
        simpa using hy
      · intro hx
        refine ⟨(eqv.symm ⟨x, hT'.1 hx⟩).1, ?_, by simp⟩
        exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    · intro S hS
      have hS' := Finset.mem_powersetCard.mp hS
      rw [Finset.prod_image]
      · rw [← Finset.prod_attach S pad]
        apply Finset.prod_congr rfl
        intro j _
        have hlt : j.1.1 < U.card := (Finset.mem_filter.mp (hS'.1 j.2)).2
        simp [pad, eqv, hlt]
      · intro a _ b _ hab
        have h1 := eqv.injective (Subtype.ext hab)
        exact Subtype.ext (congrArg (fun z : imgU => z.1) h1)
  rw [← helem_eq, ← hsum_eq]
  exact elemSym_fin_le_maclaurin hM k pad hpad_nn

/-! ### 4. Pointwise and Expectation Bounds on `bucketCover` -/

/-- Worst-case (`h = 0`) per-position coverage cap for `r` visits:
`(9! / (2^17)^9) * C(9*r, 9)`. -/
noncomputable def w0 (r : Nat) : ℝ :=
  (Nat.factorial 9 : ℝ) / ((2 : ℝ) ^ 17) ^ 9 * (Nat.choose (9 * r) 9 : ℝ)

theorem w0_nonneg (r : Nat) : 0 ≤ w0 r := by unfold w0; positivity

/-- Support finset of leaves touched by `rows`. -/
def touchedLeaves (rows : List (CporsIdx × CporsH)) : Finset (BitVec 17) :=
  (rows.flatMap fun r => List.ofFn r.1).toFinset

theorem leafWeight_eq_zero_of_notMem {rows : List (CporsIdx × CporsH)} {x : BitVec 17}
    (hx : x ∉ touchedLeaves rows) : leafWeight rows x = 0 := by
  have hno : ¬ ∃ r ∈ rows, ∃ j : Fin 9, r.1 j = x := by
    rintro ⟨r, hr, j, rfl⟩
    apply hx
    simp only [touchedLeaves, List.mem_toFinset, List.mem_flatMap, List.mem_ofFn]
    exact ⟨r, hr, j, rfl⟩
  have hno0 : ¬ ∃ r ∈ rows, ∃ j : Fin 9, r.1 j = x ∧ r.2 j = false := by
    rintro ⟨r, hr, j, hxj, _⟩; exact hno ⟨r, hr, j, hxj⟩
  unfold leafWeight leafWeightNat
  simp [hno0, hno]

theorem card_touchedLeaves_le (rows : List (CporsIdx × CporsH)) :
    (touchedLeaves rows).card ≤ 9 * rows.length := by
  unfold touchedLeaves
  calc (rows.flatMap fun r => List.ofFn r.1).toFinset.card
      ≤ (rows.flatMap fun r => List.ofFn r.1).length := List.toFinset_card_le _
    _ = (rows.map fun r => (List.ofFn r.1).length).sum := List.length_flatMap
    _ = (rows.map fun _ => 9).sum := by simp
    _ = 9 * rows.length := by simp [List.sum_replicate, mul_comm]

/-- Sum of raw individual `(c - h)/c ∈ {1/2, 1}` weights across all `9 * rows.length` slots. -/
noncomputable def sumWeight (rows : List (CporsIdx × CporsH)) : ℝ :=
  (rows.map fun r => ∑ j : Fin 9, if r.2 j then (1 / 2 : ℝ) else 1).sum

theorem sum_leafWeight_le_sumWeight (rows : List (CporsIdx × CporsH)) :
    ∑ x ∈ touchedLeaves rows, leafWeight rows x ≤ sumWeight rows := by
  have hpt : ∀ x : BitVec 17,
      leafWeight rows x ≤
        (rows.map fun r => ∑ j : Fin 9, if r.1 j = x then (if r.2 j then (1 / 2 : ℝ) else 1) else 0).sum := by
    intro x
    have hnn_row : ∀ r : CporsIdx × CporsH,
        0 ≤ ∑ j : Fin 9, if r.1 j = x then (if r.2 j then (1 / 2 : ℝ) else 1) else 0 :=
      fun r => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    have hge_elem : ∀ r ∈ rows, ∀ j : Fin 9, r.1 j = x →
        (if r.2 j then (1 / 2 : ℝ) else 1) ≤
          (rows.map fun r => ∑ j : Fin 9, if r.1 j = x then (if r.2 j then (1 / 2 : ℝ) else 1) else 0).sum := by
      intro r hr j hxj
      have h1 : (if r.2 j then (1 / 2 : ℝ) else 1) ≤
          ∑ j' : Fin 9, if r.1 j' = x then (if r.2 j' then (1 / 2 : ℝ) else 1) else 0 := by
        have := Finset.single_le_sum (f := fun j' : Fin 9 =>
            if r.1 j' = x then (if r.2 j' then (1 / 2 : ℝ) else 1) else 0)
          (fun j' _ => by split_ifs <;> positivity) (Finset.mem_univ j)
        simpa [hxj] using this
      have h2 : (∑ j' : Fin 9, if r.1 j' = x then (if r.2 j' then (1 / 2 : ℝ) else 1) else 0) ≤
          (rows.map fun r => ∑ j' : Fin 9, if r.1 j' = x then (if r.2 j' then (1 / 2 : ℝ) else 1) else 0).sum := by
        exact List.single_le_sum (fun y hy => by
          rw [List.mem_map] at hy; obtain ⟨r', _, rfl⟩ := hy; exact hnn_row r')
          _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
      exact h1.trans h2
    unfold leafWeight leafWeightNat
    split_ifs with h0 h1
    · obtain ⟨r, hr, j, hxj, hf⟩ := h0
      have := hge_elem r hr j hxj
      simpa [hf] using this
    · obtain ⟨r, hr, j, hxj⟩ := h1
      have := hge_elem r hr j hxj
      have hle : (1 : ℝ) / 2 ≤ if r.2 j then (1 / 2 : ℝ) else 1 := by split_ifs <;> norm_num
      linarith
    · norm_num
      exact List.sum_nonneg fun y hy => by
        rw [List.mem_map] at hy; obtain ⟨r', _, rfl⟩ := hy; exact hnn_row r'
  calc ∑ x ∈ touchedLeaves rows, leafWeight rows x
      ≤ ∑ x : BitVec 17, leafWeight rows x :=
        Finset.sum_le_univ_sum_of_nonneg (leafWeight_nonneg rows)
    _ ≤ ∑ x : BitVec 17,
          (rows.map fun r => ∑ j : Fin 9, if r.1 j = x then (if r.2 j then (1 / 2 : ℝ) else 1) else 0).sum :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = sumWeight rows := by
        clear hpt
        unfold sumWeight
        induction rows with
        | nil =>
            simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero]
        | cons r rs ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [Finset.sum_add_distrib, ih]
            refine congrArg (· + sumWeight rs) ?_
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_ite_eq Finset.univ (r.1 j), if_pos (Finset.mem_univ _)]

/-- Universal cap `bucketCover rows ≤ 1`. -/
theorem bucketCover_le_one (rows : List (CporsIdx × CporsH)) : bucketCover rows ≤ 1 := by
  unfold bucketCover e9 elemSym
  have he : ∑ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9, ∏ x ∈ S, leafWeight rows x ≤
      (Nat.choose (2 ^ 17) 9 : ℝ) := by
    calc ∑ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9, ∏ x ∈ S, leafWeight rows x
        ≤ ∑ _S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9, (1 : ℝ) :=
          Finset.sum_le_sum fun S _ => Finset.prod_le_one
            (fun x _ => leafWeight_nonneg rows x) (fun x _ => leafWeight_le_one rows x)
      _ = (Nat.choose (2 ^ 17) 9 : ℝ) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, card_bitvec_eq,
            nsmul_eq_mul, mul_one]
  have hfact : (Nat.factorial 9 : ℝ) * (Nat.choose (2 ^ 17) 9 : ℝ) ≤ ((2 : ℝ) ^ 17) ^ 9 := by
    have hnat : Nat.factorial 9 * Nat.choose (2 ^ 17) 9 ≤ (2 ^ 17) ^ 9 := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (2 ^ 17) 9
    exact_mod_cast hnat
  calc (Nat.factorial 9 : ℝ) / ((2 : ℝ) ^ 17) ^ 9 *
        ∑ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9, ∏ x ∈ S, leafWeight rows x
      ≤ (Nat.factorial 9 : ℝ) / ((2 : ℝ) ^ 17) ^ 9 * (Nat.choose (2 ^ 17) 9 : ℝ) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((Nat.factorial 9 : ℝ) * (Nat.choose (2 ^ 17) 9 : ℝ)) / ((2 : ℝ) ^ 17) ^ 9 := by ring
    _ ≤ ((2 : ℝ) ^ 17) ^ 9 / ((2 : ℝ) ^ 17) ^ 9 :=
        div_le_div_of_nonneg_right hfact (by positivity)
    _ = 1 := div_self (by positivity)

/-- Worst-case (`h = 0`) bound `bucketCover rows ≤ w0 rows.length`. -/
theorem bucketCover_le_w0 (rows : List (CporsIdx × CporsH)) :
    bucketCover rows ≤ w0 rows.length := by
  unfold bucketCover w0 e9
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [elemSym_subset_eq (Finset.subset_univ (touchedLeaves rows)) 9 _
    (fun x _ hx => leafWeight_eq_zero_of_notMem hx)]
  unfold elemSym
  calc ∑ S ∈ (touchedLeaves rows).powersetCard 9, ∏ x ∈ S, leafWeight rows x
      ≤ ∑ _S ∈ (touchedLeaves rows).powersetCard 9, (1 : ℝ) :=
        Finset.sum_le_sum fun S _ => Finset.prod_le_one
          (fun x _ => leafWeight_nonneg rows x) (fun x _ => leafWeight_le_one rows x)
    _ = (Nat.choose (touchedLeaves rows).card 9 : ℝ) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
    _ ≤ (Nat.choose (9 * rows.length) 9 : ℝ) := by
        exact_mod_cast Nat.choose_le_choose 9 (card_touchedLeaves_le rows)

/-- **Pointwise Maclaurin height-sum bound:**
For `rows.length = r ≥ 1`, `bucketCover rows ≤ w0 r * (sumWeight rows / (9 * r))^9`. -/
theorem bucketCover_le_maclaurin {rows : List (CporsIdx × CporsH)} (hr : 0 < rows.length) :
    bucketCover rows ≤ w0 rows.length * (sumWeight rows / (9 * rows.length : ℝ)) ^ 9 := by
  unfold bucketCover w0 e9
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [elemSym_subset_eq (Finset.subset_univ (touchedLeaves rows)) 9 _
    (fun x _ hx => leafWeight_eq_zero_of_notMem hx)]
  have hM : 0 < 9 * rows.length := by omega
  have hmac := elemSym_le_maclaurin (card_touchedLeaves_le rows) hM 9 (leafWeight rows)
    (fun x _ => leafWeight_nonneg rows x)
  refine hmac.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsum_nn : 0 ≤ ∑ x ∈ touchedLeaves rows, leafWeight rows x :=
    Finset.sum_nonneg fun x _ => leafWeight_nonneg rows x
  have hcast : ((9 * rows.length : Nat) : ℝ) = 9 * (rows.length : ℝ) := by push_cast; ring
  rw [hcast]
  exact pow_le_pow_left₀ (div_nonneg hsum_nn (by positivity))
    (div_le_div_of_nonneg_right (sum_leafWeight_le_sumWeight rows) (by positivity)) 9

/-! ### 5. Exact Height Expectation Bound (`expected_bucketCover_le`) -/

private def hitSlots {r : Nat} (ss : Fin r → CporsIdx) (x : BitVec 17) : Finset (Fin r × Fin 9) :=
  Finset.univ.filter fun ij => ss ij.1 ij.2 = x

private theorem leafWeight_eq_hitSlots {r : Nat} (ss : Fin r → CporsIdx) (hs : Fin r → CporsH)
    (x : BitVec 17) :
    leafWeight (List.ofFn fun i => (ss i, hs i)) x =
      if (hitSlots ss x).Nonempty then
        if ∀ ij ∈ hitSlots ss x, hs ij.1 ij.2 = true then (1 / 2 : ℝ) else 1
      else 0 := by
  have hmem_iff : ∀ p, p ∈ List.ofFn (fun i : Fin r => (ss i, hs i)) ↔ ∃ i : Fin r, (ss i, hs i) = p :=
    fun p => List.mem_ofFn
  unfold leafWeight leafWeightNat
  by_cases hne : (hitSlots ss x).Nonempty
  · have hex1 : ∃ p ∈ List.ofFn (fun i : Fin r => (ss i, hs i)), ∃ j : Fin 9, p.1 j = x := by
      obtain ⟨⟨i, j⟩, hij⟩ := hne
      simp only [hitSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      exact ⟨(ss i, hs i), (hmem_iff _).mpr ⟨i, rfl⟩, j, hij⟩
    by_cases hall : ∀ ij ∈ hitSlots ss x, hs ij.1 ij.2 = true
    · have hno0 : ¬ ∃ p ∈ List.ofFn (fun i : Fin r => (ss i, hs i)), ∃ j : Fin 9, p.1 j = x ∧ p.2 j = false := by
        rintro ⟨p, hp, j, hxj, hf⟩
        obtain ⟨i, rfl⟩ := (hmem_iff p).mp hp
        dsimp only at hxj hf
        have hij : (i, j) ∈ hitSlots ss x := by simp [hitSlots, hxj]
        have ht := hall (i, j) hij
        dsimp only at ht
        rw [ht] at hf; cases hf
      rw [if_pos hne, if_pos hall, if_neg hno0, if_pos hex1]; norm_num
    · have hex0 : ∃ p ∈ List.ofFn (fun i : Fin r => (ss i, hs i)), ∃ j : Fin 9, p.1 j = x ∧ p.2 j = false := by
        push Not at hall
        obtain ⟨⟨i, j⟩, hij, hnt⟩ := hall
        simp only [hitSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hij
        have hf : hs i j = false := Bool.eq_false_iff.mpr hnt
        exact ⟨(ss i, hs i), (hmem_iff _).mpr ⟨i, rfl⟩, j, hij, hf⟩
      simp only [hne, hall, hex0, ↓reduceIte, Nat.cast_ofNat]
      norm_num
  · have hno1 : ¬ ∃ p ∈ List.ofFn (fun i : Fin r => (ss i, hs i)), ∃ j : Fin 9, p.1 j = x := by
      rintro ⟨p, hp, j, hxj⟩
      obtain ⟨i, rfl⟩ := (hmem_iff p).mp hp
      dsimp only at hxj
      exact hne ⟨(i, j), by simp [hitSlots, hxj]⟩
    have hno0 : ¬ ∃ p ∈ List.ofFn (fun i : Fin r => (ss i, hs i)), ∃ j : Fin 9, p.1 j = x ∧ p.2 j = false := by
      rintro ⟨p, hp, j, hxj, _⟩; exact hno1 ⟨p, hp, j, hxj⟩
    simp only [hne, hno0, hno1, ↓reduceIte, Nat.cast_zero, zero_div]

private def extBool {ι : Type*} [DecidableEq ι] (R : Finset ι) (f : R → Bool) (i : ι) : Bool :=
  if hi : i ∈ R then f ⟨i, hi⟩ else false

private theorem sum_prod_disjoint_bool {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (S : Finset β) (R : Finset ι) (dom : β → Finset ι)
    (hsub : ∀ x ∈ S, dom x ⊆ R)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (dom a) (dom b))
    (g : β → (ι → Bool) → ℝ)
    (hloc : ∀ x ∈ S, ∀ f₁ f₂ : ι → Bool, (∀ i ∈ dom x, f₁ i = f₂ i) → g x f₁ = g x f₂) :
    (∑ f : R → Bool, ∏ x ∈ S, g x (extBool R f)) / (2 : ℝ) ^ R.card =
      ∏ x ∈ S, ((∑ h : dom x → Bool, g x (extBool (dom x) h)) / (2 : ℝ) ^ (dom x).card) := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Fintype.card_coe, nsmul_eq_mul, mul_one]
      have : ((2 ^ R.card : Nat) : ℝ) = (2 : ℝ) ^ R.card := by push_cast; rfl
      rw [this, div_self (by positivity)]
  | @insert a S ha ih =>
      have hdaR : dom a ⊆ R := hsub a (Finset.mem_insert_self a S)
      let R' : Finset ι := R \ dom a
      have hsubS : ∀ x ∈ S, dom x ⊆ R' := by
        intro x hx i hi
        refine Finset.mem_sdiff.mpr ⟨hsub x (Finset.mem_insert_of_mem hx) hi, ?_⟩
        have hda := hdisj a (Finset.mem_insert_self a S) x (Finset.mem_insert_of_mem hx)
          (fun h => ha (h ▸ hx))
        exact Finset.disjoint_right.mp hda hi
      have hdisjS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (dom x) (dom y) :=
        fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
      have hlocS : ∀ x ∈ S, ∀ f₁ f₂ : ι → Bool, (∀ i ∈ dom x, f₁ i = f₂ i) → g x f₁ = g x f₂ :=
        fun x hx => hloc x (Finset.mem_insert_of_mem hx)
      let splitEquiv : (R → Bool) ≃ (dom a → Bool) × (R' → Bool) :=
        { toFun := fun f => (fun i => f ⟨i.1, hdaR i.2⟩, fun i => f ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
          invFun := fun p i =>
            if hi : i.1 ∈ dom a then p.1 ⟨i.1, hi⟩
            else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
          left_inv := fun f => by
            funext ⟨i, hi⟩
            by_cases hia : i ∈ dom a <;> simp [hia]
          right_inv := fun ⟨p1, p2⟩ => by
            ext ⟨i, hi⟩
            · simp [hi]
            · have hni : i ∉ dom a := (Finset.mem_sdiff.mp hi).2
              simp [hni] }
      have hcard : R.card = (dom a).card + R'.card := by
        have h1 : R'.card + (dom a).card = R.card := Finset.card_sdiff_add_card_eq_card hdaR
        omega
      rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
      have hfactor : ∀ (p1 : dom a → Bool) (p2 : R' → Bool),
          ∏ x ∈ insert a S, g x (extBool R (splitEquiv.symm (p1, p2))) =
            g a (extBool (dom a) p1) * ∏ x ∈ S, g x (extBool R' p2) := by
        intro p1 p2
        rw [Finset.prod_insert ha]
        congr 1
        · apply hloc a (Finset.mem_insert_self a S)
          intro i hi
          simp [extBool, splitEquiv, hdaR hi, hi]
        · apply Finset.prod_congr rfl
          intro x hx
          apply hloc x (Finset.mem_insert_of_mem hx)
          intro i hi
          have hiR' : i ∈ R' := hsubS x hx hi
          have hiR : i ∈ R := (Finset.mem_sdiff.mp hiR').1
          have hnia : i ∉ dom a := (Finset.mem_sdiff.mp hiR').2
          simp [extBool, splitEquiv, hiR, hiR', hnia]
      simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hcard, pow_add, mul_div_mul_comm, ih R' hsubS hdisjS hlocS, Finset.prod_insert ha]

private noncomputable def avgLeaf {r : Nat} (ss : Fin r → CporsIdx) (x : BitVec 17) : ℝ :=
  if (hitSlots ss x).card = 0 then 0 else 1 - (1 / 2 : ℝ) ^ ((hitSlots ss x).card + 1)

private theorem avgLeaf_nonneg {r : Nat} (ss : Fin r → CporsIdx) (x : BitVec 17) :
    0 ≤ avgLeaf ss x := by
  unfold avgLeaf
  split_ifs
  · exact le_rfl
  · have h : (1 / 2 : ℝ) ^ ((hitSlots ss x).card + 1) ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    linarith

private theorem avgLeaf_le_three_fourths_mul {r : Nat} (ss : Fin r → CporsIdx) (x : BitVec 17) :
    avgLeaf ss x ≤ (3 / 4 : ℝ) * ((hitSlots ss x).card : ℝ) := by
  unfold avgLeaf
  set m := (hitSlots ss x).card
  split_ifs with hm
  · simp [hm]
  · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hm) with hm1 | hm2
    · rw [← hm1]; norm_num
    · have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
      linarith

private theorem single_leaf_avg {r : Nat} (ss : Fin r → CporsIdx) (x : BitVec 17) :
    (∑ h : hitSlots ss x → Bool,
        (if (hitSlots ss x).Nonempty then
          if ∀ ij ∈ hitSlots ss x, extBool (hitSlots ss x) h ij = true then (1 / 2 : ℝ) else 1
        else 0)) / (2 : ℝ) ^ (hitSlots ss x).card = avgLeaf ss x := by
  unfold avgLeaf
  by_cases hne : (hitSlots ss x).Nonempty
  · have hm0 : (hitSlots ss x).card ≠ 0 := Finset.card_ne_zero.mpr hne
    simp only [hne, hm0, ↓reduceIte]
    let allTrue : hitSlots ss x → Bool := fun _ => true
    have hall_iff : ∀ h : hitSlots ss x → Bool,
        (∀ ij ∈ hitSlots ss x, extBool (hitSlots ss x) h ij = true) ↔ h = allTrue := by
      intro h
      constructor
      · intro hh; funext ⟨ij, hij⟩; simpa [extBool, hij, allTrue] using hh ij hij
      · rintro rfl ij hij; simp [extBool, hij, allTrue]
    simp_rw [hall_iff]
    have h1 : ∀ h : hitSlots ss x → Bool,
        (if h = allTrue then (1 / 2 : ℝ) else 1) = 1 - (if h = allTrue then (1 / 2 : ℝ) else 0) := by
      intro h; split_ifs <;> norm_num
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ allTrue, if_pos (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    have hpow_ne : (2 : ℝ) ^ (hitSlots ss x).card ≠ 0 := by positivity
    have hcast : ((2 ^ (hitSlots ss x).card : Nat) : ℝ) = (2 : ℝ) ^ (hitSlots ss x).card := by
      push_cast; rfl
    rw [hcast, sub_div, div_self hpow_ne, pow_succ, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  · have hm0 : (hitSlots ss x).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    simp only [hne, hm0, ↓reduceIte, Finset.sum_const_zero, zero_div]

/-- **Uniform average over chain heights `hs : Fin r → CporsH`:**
For ANY `r : Nat` and ANY fixed `ss : Fin r → CporsIdx`,
the average of `bucketCover` over all `2^(9*r)` height vectors `hs` is at most `w0 r * (3/4)^9`. -/
theorem expected_bucketCover_le {r : Nat} (ss : Fin r → CporsIdx) :
    (∑ hs : Fin r → CporsH, bucketCover (List.ofFn fun i => (ss i, hs i))) /
        ((2 : ℝ) ^ (9 * r)) ≤
      w0 r * (3 / 4 : ℝ) ^ 9 := by
  unfold bucketCover w0 e9
  rw [← Finset.mul_sum, mul_div_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold elemSym
  rw [Finset.sum_comm, Finset.sum_div]
  let Udom : Finset (Fin r × Fin 9) := Finset.univ
  let curEquiv : (Udom → Bool) ≃ (Fin r → CporsH) :=
    { toFun := fun f i j => f ⟨(i, j), Finset.mem_univ _⟩
      invFun := fun hs ij => hs ij.1.1 ij.1.2
      left_inv := fun f => by funext ⟨⟨i, j⟩, _⟩; rfl
      right_inv := fun hs => by funext i j; rfl }
  have hcard_univ : Udom.card = 9 * r := by
    simp [Udom, mul_comm]
  have hterm : ∀ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9,
      (∑ hs : Fin r → CporsH, ∏ x ∈ S, leafWeight (List.ofFn fun i => (ss i, hs i)) x) /
        ((2 : ℝ) ^ (9 * r)) = ∏ x ∈ S, avgLeaf ss x := by
    intro S _
    rw [← Equiv.sum_comp curEquiv, ← hcard_univ]
    let g : BitVec 17 → ((Fin r × Fin 9) → Bool) → ℝ := fun x f =>
      if (hitSlots ss x).Nonempty then
        if ∀ ij ∈ hitSlots ss x, f ij = true then (1 / 2 : ℝ) else 1
      else 0
    have heq_f : ∀ f : Udom → Bool,
        ∏ x ∈ S, leafWeight (List.ofFn fun i => (ss i, curEquiv f i)) x =
          ∏ x ∈ S, g x (extBool Udom f) := by
      intro f
      apply Finset.prod_congr rfl
      intro x _
      rw [leafWeight_eq_hitSlots]
      simp [g, curEquiv, extBool, Udom]
    simp_rw [heq_f]
    rw [sum_prod_disjoint_bool S Udom (hitSlots ss) (fun _ _ => Finset.subset_univ _)
      (fun a _ b _ hab => Finset.disjoint_filter.mpr fun ij _ ha hb => hab (ha.symm.trans hb))
      g (fun x _ f₁ f₂ hfg => by
        simp only [g]
        by_cases hne : (hitSlots ss x).Nonempty
        · rw [if_pos hne, if_pos hne]
          have hiff : (∀ ij ∈ hitSlots ss x, f₁ ij = true) ↔ (∀ ij ∈ hitSlots ss x, f₂ ij = true) :=
            ⟨fun h ij hij => (hfg ij hij) ▸ h ij hij, fun h ij hij => (hfg ij hij).symm ▸ h ij hij⟩
          by_cases h1 : ∀ ij ∈ hitSlots ss x, f₁ ij = true
          · rw [if_pos h1, if_pos (hiff.mp h1)]
          · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
        · rw [if_neg hne, if_neg hne])]
    apply Finset.prod_congr rfl
    intro x _
    exact single_leaf_avg ss x
  rw [Finset.sum_congr rfl hterm]
  by_cases hr0 : r = 0
  · subst hr0
    have hzero : ∀ x : BitVec 17, avgLeaf ss x = 0 := by
      intro x
      have hemp : hitSlots ss x = ∅ := by ext ⟨i, _⟩; exact Fin.elim0 i
      simp [avgLeaf, hemp]
    simp only [Nat.mul_zero, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
    have hsum0 : ∑ S ∈ (Finset.univ : Finset (BitVec 17)).powersetCard 9, ∏ x ∈ S, avgLeaf ss x = 0 := by
      apply Finset.sum_eq_zero
      intro S hS
      have hcardS : S.card = 9 := (Finset.mem_powersetCard.mp hS).2
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact Finset.prod_eq_zero hx (hzero x)
    exact le_of_eq hsum0
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    let U : Finset (BitVec 17) := Finset.univ.image fun ij : Fin r × Fin 9 => ss ij.1 ij.2
    have hU_card : U.card ≤ 9 * r := by
      calc U.card ≤ (Finset.univ : Finset (Fin r × Fin 9)).card := Finset.card_image_le
        _ = 9 * r := by simp [mul_comm]
    have hzero : ∀ x ∈ (Finset.univ : Finset (BitVec 17)), x ∉ U → avgLeaf ss x = 0 := by
      intro x _ hx
      have hemp : hitSlots ss x = ∅ := by
        ext ij
        simp only [hitSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h
        exact hx (Finset.mem_image.mpr ⟨ij, Finset.mem_univ _, h⟩)
      simp [avgLeaf, hemp]
    have heqU : elemSym Finset.univ 9 (avgLeaf ss) = elemSym U 9 (avgLeaf ss) :=
      elemSym_subset_eq (Finset.subset_univ U) 9 (avgLeaf ss) hzero
    change elemSym Finset.univ 9 (avgLeaf ss) ≤ (Nat.choose (9 * r) 9 : ℝ) * (3 / 4 : ℝ) ^ 9
    rw [heqU]
    have hmac := elemSym_le_maclaurin hU_card (by omega : 0 < 9 * r) 9 (avgLeaf ss)
      (fun x _ => avgLeaf_nonneg ss x)
    refine hmac.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hsum_card : ∑ x ∈ U, (hitSlots ss x).card = 9 * r := by
      have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin r × Fin 9)))
        (t := U) (g := fun ij => ss ij.1 ij.2)
      have hfilt : (Finset.univ.filter fun ij : Fin r × Fin 9 => ss ij.1 ij.2 ∈ U) = Finset.univ := by
        ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, U]
        exact Finset.mem_image.mpr ⟨ij, Finset.mem_univ _, rfl⟩
      rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
      have hcomm : r * 9 = 9 * r := mul_comm r 9
      exact this.trans hcomm
    have hsum_le : ∑ x ∈ U, avgLeaf ss x ≤ (3 / 4 : ℝ) * ((9 * r : Nat) : ℝ) := by
      calc ∑ x ∈ U, avgLeaf ss x
          ≤ ∑ x ∈ U, (3 / 4 : ℝ) * ((hitSlots ss x).card : ℝ) :=
            Finset.sum_le_sum fun x _ => avgLeaf_le_three_fourths_mul ss x
        _ = (3 / 4 : ℝ) * ∑ x ∈ U, ((hitSlots ss x).card : ℝ) := by rw [← Finset.mul_sum]
        _ = (3 / 4 : ℝ) * ((9 * r : Nat) : ℝ) := by
            rw [← Nat.cast_sum, hsum_card]
    have hnn : 0 ≤ ∑ x ∈ U, avgLeaf ss x := Finset.sum_nonneg fun x _ => avgLeaf_nonneg ss x
    have hdiv : (∑ x ∈ U, avgLeaf ss x) / ((9 * r : Nat) : ℝ) ≤ 3 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact pow_le_pow_left₀ (div_nonneg hnn (by positivity)) hdiv 9

/-! ### 6. Exact Rademacher Hoeffding Tail on `{1/2, 1}` Weights -/

private theorem cosh_le_exp_half_sq (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  have h1 : HasSum (fun n : Nat => u ^ n / (Nat.factorial n : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have h2 : HasSum (fun n : Nat => (-u) ^ n / (Nat.factorial n : ℝ)) (Real.exp (-u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-u)
  have hadd : HasSum (fun n : Nat => (u ^ n + (-u) ^ n) / (2 * (Nat.factorial n : ℝ)))
      ((Real.exp u + Real.exp (-u)) / 2) := by
    have hs := (h1.add h2).div_const 2
    have hfun : (fun n : Nat => (u ^ n / (Nat.factorial n : ℝ) + (-u) ^ n / (Nat.factorial n : ℝ)) / 2) =
        (fun n : Nat => (u ^ n + (-u) ^ n) / (2 * (Nat.factorial n : ℝ))) := by
      funext n; ring
    rwa [hfun] at hs
  have h3 : HasSum (fun k : Nat => (u ^ 2 / 2) ^ k / (Nat.factorial k : ℝ))
      (Real.exp (u ^ 2 / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (u ^ 2 / 2)
  have hpair : HasSum (fun k : Nat => u ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))
      ((Real.exp u + Real.exp (-u)) / 2) := by
    have hzero_odd : ∀ n : Nat, ¬ Even n → (u ^ n + (-u) ^ n) / (2 * (Nat.factorial n : ℝ)) = 0 := by
      intro n hn
      have hodd : Odd n := Nat.not_even_iff_odd.mp hn
      rw [hodd.neg_pow]; ring
    have heven : ∀ k : Nat, (u ^ (2 * k) + (-u) ^ (2 * k)) / (2 * (Nat.factorial (2 * k) : ℝ)) =
        u ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
      intro k
      have : (-u) ^ (2 * k) = u ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
      rw [this]; ring
    have hcomp : HasSum (fun k : Nat => (u ^ (2 * k) + (-u) ^ (2 * k)) / (2 * (Nat.factorial (2 * k) : ℝ)))
        ((Real.exp u + Real.exp (-u)) / 2) := by
      have hinj : Function.Injective (fun k : Nat => 2 * k) := fun a b h => by dsimp at h; omega
      refine (Function.Injective.hasSum_iff hinj ?_).mpr hadd
      intro n hn
      apply hzero_odd n
      rintro ⟨k, hk⟩
      exact hn ⟨k, by dsimp; omega⟩
    simpa only [heven] using hcomp
  refine hasSum_le (fun k => ?_) hpair h3
  have hfact_nat : 2 ^ k * Nat.factorial k ≤ Nat.factorial (2 * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Nat.factorial_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ]
        have h1 : 2 * (k + 1) ≤ (2 * k + 1 + 1) * (2 * k + 1) := by nlinarith
        calc 2 ^ k * 2 * ((k + 1) * Nat.factorial k)
            = (2 * (k + 1)) * (2 ^ k * Nat.factorial k) := by ring
          _ ≤ ((2 * k + 1 + 1) * (2 * k + 1)) * Nat.factorial (2 * k) := Nat.mul_le_mul h1 ih
          _ = (2 * k + 1 + 1) * ((2 * k + 1) * Nat.factorial (2 * k)) := by ring
  have hfact : (2 : ℝ) ^ k * (Nat.factorial k : ℝ) ≤ (Nat.factorial (2 * k) : ℝ) := by
    exact_mod_cast hfact_nat
  have hpow : (u ^ 2 / 2) ^ k / (Nat.factorial k : ℝ) =
      u ^ (2 * k) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
    rw [div_pow, pow_mul, div_div]
  rw [hpow]
  have hu2 : 0 ≤ u ^ (2 * k) := by rw [pow_mul]; positivity
  exact div_le_div_of_nonneg_left hu2 (by positivity) hfact

/-- **Exact Hoeffding bound for `M = 9 * r` i.i.d. uniform `{1/2, 1}` chain-height weights:**
The fraction of `hs : Fin r → CporsH` with `sumWeight_hs hs ≥ z * (9 * r)` is at most
`exp(-8 * 9 * r * (z - 3/4)^2)` for any `z ≥ 3/4`. -/
theorem hoeffding_sumWeight {r : Nat} (_hr : 0 < r) {z : ℝ} (hz : 3 / 4 ≤ z) :
    ((Finset.univ.filter fun hs : Fin r → CporsH =>
        z * (9 * r : ℝ) ≤ ∑ i : Fin r, ∑ j : Fin 9, if hs i j then (1 / 2 : ℝ) else 1).card : ℝ) /
      ((2 : ℝ) ^ (9 * r)) ≤
      Real.exp (-8 * (9 * r : ℝ) * (z - 3 / 4) ^ 2) := by
  let δ : ℝ := z - 3 / 4
  have hδ : 0 ≤ δ := sub_nonneg.mpr hz
  let t : ℝ := 16 * δ
  have ht : 0 ≤ t := by positivity
  let S : Finset (Fin r → CporsH) := Finset.univ.filter fun hs =>
    z * (9 * r : ℝ) ≤ ∑ i : Fin r, ∑ j : Fin 9, if hs i j then (1 / 2 : ℝ) else 1
  let X : (Fin r → CporsH) → ℝ := fun hs =>
    ∑ i : Fin r, ∑ j : Fin 9, if hs i j then (-(1 / 4) : ℝ) else (1 / 4 : ℝ)
  have hX_eq : ∀ hs, X hs =
      (∑ i : Fin r, ∑ j : Fin 9, if hs i j then (1 / 2 : ℝ) else 1) - (3 / 4 : ℝ) * (9 * r : ℝ) := by
    intro hs
    have h1 : ∀ i j, (if hs i j then (-(1 / 4) : ℝ) else (1 / 4 : ℝ)) =
        (if hs i j then (1 / 2 : ℝ) else 1) - 3 / 4 := by
      intro i j; cases hs i j <;> norm_num
    simp only [X, h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hmarkov : (S.card : ℝ) * Real.exp (t * (δ * (9 * r : ℝ))) ≤
      ∑ hs : Fin r → CporsH, Real.exp (t * X hs) := by
    calc (S.card : ℝ) * Real.exp (t * (δ * (9 * r : ℝ)))
        = ∑ _hs ∈ S, Real.exp (t * (δ * (9 * r : ℝ))) := by simp
      _ ≤ ∑ hs ∈ S, Real.exp (t * X hs) := by
          apply Finset.sum_le_sum
          intro hs hhs
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ ht
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hhs
          rw [hX_eq hs]
          unfold δ; linarith
      _ ≤ ∑ hs : Fin r → CporsH, Real.exp (t * X hs) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => le_of_lt (Real.exp_pos _)
  have hfactor : ∑ hs : Fin r → CporsH, Real.exp (t * X hs) =
      (Real.exp (t / 4) + Real.exp (-(t / 4))) ^ (9 * r) := by
    let e : ((Fin r × Fin 9) → Bool) ≃ (Fin r → CporsH) :=
      { toFun := fun f i j => f (i, j)
        invFun := fun hs ij => hs ij.1 ij.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e]
    have hprod : ∀ f : (Fin r × Fin 9) → Bool,
        Real.exp (t * X (e f)) =
          ∏ ij : Fin r × Fin 9, Real.exp (t * (if f ij then (-(1 / 4) : ℝ) else (1 / 4 : ℝ))) := by
      intro f
      unfold X
      rw [← Fintype.sum_prod_type', Finset.mul_sum, Real.exp_sum]
      rfl
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin r × Fin 9) (b : Bool) =>
        Real.exp (t * (if b then (-(1 / 4) : ℝ) else (1 / 4 : ℝ))))]
    have hbool : ∀ _ : Fin r × Fin 9,
        ∑ b : Bool, Real.exp (t * (if b then (-(1 / 4) : ℝ) else (1 / 4 : ℝ))) =
          Real.exp (t / 4) + Real.exp (-(t / 4)) := by
      intro _
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring_nf
    rw [Finset.prod_congr rfl fun ij _ => hbool ij]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_comm]
  have hmgf : (∑ hs : Fin r → CporsH, Real.exp (t * X hs)) / ((2 : ℝ) ^ (9 * r)) ≤
      Real.exp ((9 * r : ℝ) * ((t / 4) ^ 2 / 2)) := by
    rw [hfactor, ← div_pow]
    calc ((Real.exp (t / 4) + Real.exp (-(t / 4))) / 2) ^ (9 * r)
        ≤ (Real.exp ((t / 4) ^ 2 / 2)) ^ (9 * r) :=
          pow_le_pow_left₀ (by positivity) (cosh_le_exp_half_sq (t / 4)) (9 * r)
      _ = Real.exp ((9 * r : ℝ) * ((t / 4) ^ 2 / 2)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hdiv : ((S.card : ℝ) / (2 : ℝ) ^ (9 * r)) * Real.exp (t * (δ * (9 * r : ℝ))) ≤
      Real.exp ((9 * r : ℝ) * ((t / 4) ^ 2 / 2)) := by
    calc ((S.card : ℝ) / (2 : ℝ) ^ (9 * r)) * Real.exp (t * (δ * (9 * r : ℝ)))
        = ((S.card : ℝ) * Real.exp (t * (δ * (9 * r : ℝ)))) / (2 : ℝ) ^ (9 * r) := by ring
      _ ≤ (∑ hs : Fin r → CporsH, Real.exp (t * X hs)) / (2 : ℝ) ^ (9 * r) :=
          div_le_div_of_nonneg_right hmarkov (by positivity)
      _ ≤ Real.exp ((9 * r : ℝ) * ((t / 4) ^ 2 / 2)) := hmgf
  rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at hdiv
  refine hdiv.trans_eq ?_
  congr 1
  unfold t δ
  ring

end ShrincsGolfCandidate.W3.Sec.FtsCoverage

#print axioms ShrincsGolfCandidate.W3.Sec.FtsCoverage.cpors_coverage_rate_le
#print axioms ShrincsGolfCandidate.W3.Sec.FtsCoverage.elemSym_le_maclaurin
#print axioms ShrincsGolfCandidate.W3.Sec.FtsCoverage.bucketCover_le_maclaurin
#print axioms ShrincsGolfCandidate.W3.Sec.FtsCoverage.expected_bucketCover_le
#print axioms ShrincsGolfCandidate.W3.Sec.FtsCoverage.hoeffding_sumWeight
