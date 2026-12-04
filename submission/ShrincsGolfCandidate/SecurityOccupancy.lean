import ShrincsGolfCandidate.SecurityFors
import ShrincsGolfCandidate.Budgets

/-!
# Lifetime Tape Occupancy Concentration (`E[surplus] ≤ 1 / 2^256`)

Proves the adaptive FORS+PoW coverage concentration bound for a uniform lifetime signing tape
`T` of length `n ≤ LIFETIME = 2^40`, where each signing slot picks a uniform hypertree position
`pos ∈ Fin (2^43)` and 9 uniform FORS leaf indices `Fin 9 → Fin (2^13)`.

Key results:
1. `prob_bins_ge_le`: for any `j ≥ 1`, `c ≥ 1`, `n ≤ 2^40`,
   `Pr[|{p | occCount h p ≥ j}| ≥ c] ≤ μ_j^c / c!` where `μ_j = 2^43 / (8^j * j!)`.
2. `expected_surplus_le`: `E[surplus T] ≤ 1 / 2^256`, where
   `forsDensity T ≤ 1 / 2^128 + surplus T`.
3. `adaptive_transcript_bound`: for any `n ≤ 2^40`, `1 ≤ Q ≤ 2^127`, and any tape-dependent
   trace of `< Q` public queries, `E_T[E[∑ q, queryRate T q]] ≤ Q / 2^127`.
-/

namespace ShrincsGolfCandidate.SecurityOccupancy

open ShrincsGolf OracleComp OracleComp.EvalDist ShrincsGolfCandidate.Params
  ShrincsGolfCandidate.SecurityFors

/-! ### Elementary `ENNReal` and `VCVio` helper lemmas -/

private theorem ennreal_div_pow (a b : ENNReal) (c : Nat) : (a / b) ^ c = a ^ c / b ^ c := by
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]

private theorem ennreal_tsum_finset_sum {α ι : Type} [DecidableEq ι] (S : Finset ι)
    (f : ι → α → ENNReal) :
    (∑' x, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∑' x, f i x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ENNReal.tsum_add, ih]

private theorem ennreal_div_le_div_iff {a b c d : ENNReal}
    (hb0 : b ≠ 0) (hbt : b ≠ ⊤) (hd0 : d ≠ 0) (hdt : d ≠ ⊤) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [ENNReal.div_le_iff hb0 hbt, div_eq_mul_inv, mul_assoc, mul_comm d⁻¹ b, ← mul_assoc,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt)]

private theorem probEvent_exists_le_sum {α ι : Type} (mx : ProbComp α) (S : Finset ι)
    (P : ι → α → Prop) :
    Pr[fun x => ∃ i ∈ S, P i x | mx] ≤ ∑ i ∈ S, Pr[P i | mx] := by
  classical
  let : DecidableEq ι := Classical.decEq ι
  simp_rw [probEvent_eq_tsum_ite]
  rw [← ennreal_tsum_finset_sum]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases h : ∃ i ∈ S, P i x
  · rw [if_pos h]
    obtain ⟨i, hi, hP⟩ := h
    have h1 := Finset.single_le_sum (f := fun j => if P j x then Pr[= x | mx] else 0)
      (fun _ _ => zero_le) hi
    simpa [hP] using h1
  · rw [if_neg h]; exact zero_le

private theorem expectedValue_finset_sum {α ι : Type} (mx : ProbComp α) (S : Finset ι)
    (f : ι → α → ENNReal) :
    expectedValue mx (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, expectedValue mx (f i) := by
  let : DecidableEq ι := Classical.decEq ι
  simp_rw [expectedValue_def, Finset.mul_sum]
  exact ennreal_tsum_finset_sum S _

private theorem expectedValue_mul_left_const {α : Type} (mx : ProbComp α) (c : ENNReal)
    (f : α → ENNReal) :
    expectedValue mx (fun x => c * f x) = c * expectedValue mx f := by
  simp_rw [expectedValue_def, mul_left_comm _ c]
  rw [ENNReal.tsum_mul_left]

/-- Position space `Fin (2^43)`. -/
abbrev Pos := Fin (2 ^ HT_HEIGHT)

/-- One row of the pre-sampled uniform lifetime signing tape: `(pos, forsIdx)`. -/
abbrev TapeRow := Pos × (Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT))

/-- Sample a uniform lifetime tape of `n` i.i.d. rows (represented as `Fin n → TapeRow`). -/
noncomputable def sampleTape (n : Nat) : ProbComp (Fin n → TapeRow) :=
  ($ᵗ (Fin n → TapeRow) : ProbComp (Fin n → TapeRow))

/-- Number of tape slots landing on position `p`. -/
def occCount {n : Nat} (t : Fin n → TapeRow) (p : Pos) : Nat :=
  (Finset.univ.filter fun i : Fin n => (t i).1 = p).card

/-- Bins (positions) with at least `j` slots. -/
def heavyBins {n : Nat} (j : Nat) (t : Fin n → TapeRow) : Finset Pos :=
  Finset.univ.filter fun p : Pos => j ≤ occCount t p

/-- Incremental 9th-power weight `w(j) = j^9 - (j - 1)^9` for `j ≥ 1`. -/
def occWeight (j : Nat) : Nat := j ^ FORS_TREES - (j - 1) ^ FORS_TREES

/-- FORS+PoW coverage upper-bound density for tape `t`: `(∑ p, occCount(t, p)^9) / 2^177`. -/
noncomputable def forsDensity {n : Nat} (t : Fin n → TapeRow) : ENNReal :=
  ((∑ p : Pos, occCount t p ^ FORS_TREES : Nat) : ENNReal) / 2 ^ 177

/-- Excess above `2^49` (corresponding to `1 / 2^128` after dividing by `2^177`). -/
def clippedSum {n : Nat} (t : Fin n → TapeRow) : Nat :=
  (∑ p : Pos, occCount t p ^ FORS_TREES) - 2 ^ 49

/-- Surplus density above `1 / 2^128`. -/
noncomputable def surplus {n : Nat} (t : Fin n → TapeRow) : ENNReal :=
  (clippedSum t : ENNReal) / 2 ^ 177

theorem forsDensity_le {n : Nat} (t : Fin n → TapeRow) :
    forsDensity t ≤ 1 / 2 ^ 128 + surplus t := by
  unfold forsDensity surplus clippedSum
  have hle : (∑ p : Pos, occCount t p ^ FORS_TREES) ≤
      2 ^ 49 + ((∑ p : Pos, occCount t p ^ FORS_TREES) - 2 ^ 49) := le_add_tsub
  have hcast : ((∑ p : Pos, occCount t p ^ FORS_TREES : Nat) : ENNReal) ≤
      (2 : ENNReal) ^ 49 + (((∑ p : Pos, occCount t p ^ FORS_TREES) - 2 ^ 49 : Nat) : ENNReal) := by
    have h1 := Nat.cast_le (α := ENNReal).mpr hle
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using h1
  have h128 : (2 : ENNReal) ^ 49 / 2 ^ 177 = 1 / 2 ^ 128 := by
    have h177 : (2 : ENNReal) ^ 177 = 2 ^ 49 * 2 ^ 128 := by rw [← pow_add]
    rw [h177]
    calc (2 : ENNReal) ^ 49 / (2 ^ 49 * 2 ^ 128)
        = (2 ^ 49 * 1) / (2 ^ 49 * 2 ^ 128) := by rw [mul_one]
      _ = 1 / 2 ^ 128 := ENNReal.mul_div_mul_left _ _ (pow_ne_zero 49 (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
  calc ((∑ p : Pos, occCount t p ^ FORS_TREES : Nat) : ENNReal) / 2 ^ 177
      ≤ ((2 : ENNReal) ^ 49 + (((∑ p : Pos, occCount t p ^ FORS_TREES) - 2 ^ 49 : Nat) : ENNReal)) / 2 ^ 177 :=
        ENNReal.div_le_div_right hcast _
    _ = (2 : ENNReal) ^ 49 / 2 ^ 177 + _ := ENNReal.add_div
    _ = 1 / 2 ^ 128 + _ := by rw [h128]

/-! ### Summation by parts: `∑ p, occCount(t, p)^9 = ∑_{j=1}^M occWeight j * (heavyBins j t).card` -/

theorem pow_eq_sum_occWeight (m M : Nat) (hm : m ≤ M) :
    m ^ FORS_TREES = ∑ j ∈ Finset.Icc 1 M, if j ≤ m then occWeight j else 0 := by
  induction M generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simp [FORS_TREES]
  | succ M ih =>
    have hicc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hicc, Finset.sum_insert (by simp)]
    by_cases hlt : m ≤ M
    · have hne : ¬ (M + 1 ≤ m) := by omega
      rw [if_neg hne, Nat.zero_add, ih m hlt]
    · have heq : m = M + 1 := by omega
      subst heq
      rw [if_pos (le_refl _)]
      have hsum : (∑ j ∈ Finset.Icc 1 M, if j ≤ M + 1 then occWeight j else 0) =
          ∑ j ∈ Finset.Icc 1 M, if j ≤ M then occWeight j else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjM := (Finset.mem_Icc.mp hj).2
        rw [if_pos (by omega), if_pos hjM]
      rw [hsum, ← ih M (le_refl M)]
      unfold occWeight
      simp only [Nat.add_sub_cancel]
      have hmono : M ^ FORS_TREES ≤ (M + 1) ^ FORS_TREES := Nat.pow_le_pow_left (by omega) _
      omega

theorem sum_occCount_pow_eq {n : Nat} (t : Fin n → TapeRow) (M : Nat) (hM : n ≤ M) :
    (∑ p : Pos, occCount t p ^ FORS_TREES) =
      ∑ j ∈ Finset.Icc 1 M, occWeight j * (heavyBins j t).card := by
  have hocc_le : ∀ p : Pos, occCount t p ≤ M := fun p => by
    unfold occCount
    exact le_trans (Finset.card_filter_le _ _) (by simpa using hM)
  calc (∑ p : Pos, occCount t p ^ FORS_TREES)
      = ∑ p : Pos, ∑ j ∈ Finset.Icc 1 M, if j ≤ occCount t p then occWeight j else 0 := by
        refine Finset.sum_congr rfl fun p _ => pow_eq_sum_occWeight _ M (hocc_le p)
    _ = ∑ j ∈ Finset.Icc 1 M, ∑ p : Pos, if j ≤ occCount t p then occWeight j else 0 :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 M, occWeight j * (heavyBins j t).card := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        rfl

theorem heavyBins_one_card_le {n : Nat} (t : Fin n → TapeRow) :
    (heavyBins 1 t).card ≤ n := by
  have hsum : (∑ p : Pos, occCount t p) = n := by
    unfold occCount
    calc (∑ p : Pos, (Finset.univ.filter fun i : Fin n => (t i).1 = p).card)
        = (Finset.univ.biUnion fun p : Pos => Finset.univ.filter fun i : Fin n => (t i).1 = p).card := by
          rw [Finset.card_biUnion]
          intro p1 _ p2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact hne (((Finset.mem_filter.mp hi1).2).symm.trans (Finset.mem_filter.mp hi2).2)
      _ = (Finset.univ : Finset (Fin n)).card := by
          apply congrArg Finset.card
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨(t i).1, rfl⟩
      _ = n := by simp
  calc (heavyBins 1 t).card
      = ∑ _p ∈ heavyBins 1 t, 1 := by simp
    _ ≤ ∑ p ∈ heavyBins 1 t, occCount t p :=
        Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
    _ ≤ ∑ p : Pos, occCount t p :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = n := hsum

theorem heavyBins_card_le {n : Nat} (j : Nat) (hj : 1 ≤ j) (t : Fin n → TapeRow) :
    (heavyBins j t).card ≤ n := by
  refine le_trans (Finset.card_le_card ?_) (heavyBins_one_card_le t)
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hj (Finset.mem_filter.mp hp).2⟩

/-! ### Elementary multinomial tail bound: `Pr[(heavyBins j t).card ≥ c] ≤ μ_j^c / c!` -/

/-- Exact probability that a uniform `t : Fin n → TapeRow` matches a fixed injective index
assignment `(ps, idx)` on `c * j` distinct slots. -/
private theorem prob_match_witness {n c j : Nat}
    (ps : Fin c → Pos) (idx : Fin c → Fin j → Fin n)
    (hinj : Function.Injective (fun uv : Fin c × Fin j => idx uv.1 uv.2)) :
    Pr[fun t : Fin n → TapeRow => ∀ u v, (t (idx u v)).1 = ps u | sampleTape n] =
      1 / ((2 ^ HT_HEIGHT : ENNReal) ^ (c * j)) := by
  unfold sampleTape
  rw [probEvent_uniformSample]
  -- Count functions `t : Fin n → TapeRow` matching the `c * j` pinned position coordinates
  let S : Finset (Fin n) := Finset.univ.image (fun uv : Fin c × Fin j => idx uv.1 uv.2)
  have hScard : S.card = c * j := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hS_le : c * j ≤ n := by
    have := Finset.card_le_univ S
    simpa [hScard] using this
  -- Split `Fin n → TapeRow` into `Fin n → Pos` and `Fin n → (Fin 9 → Fin 2^13)`
  let F := Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT)
  -- Convert numerator & denominator directly via `Fintype.card_congr` (no Fintype defeq check!)
  rw [← Fintype.card_subtype]
  have huniq : ∀ i ∈ S, ∃! uv : Fin c × Fin j, idx uv.1 uv.2 = i := by
    intro i hi
    obtain ⟨uv, _, huv⟩ := Finset.mem_image.mp hi
    exact ⟨uv, huv, fun uv' huv' => hinj (huv'.trans huv.symm)⟩
  have hnum_eq :
      @Fintype.card {t : Fin n → TapeRow // ∀ u v, (t (idx u v)).1 = ps u} _ =
      (2 ^ HT_HEIGHT) ^ (n - c * j) * (Fintype.card F) ^ n := by
    trans Fintype.card (({i : Fin n // i ∉ S} → Pos) × (Fin n → F))
    · refine Fintype.card_congr
        { toFun := fun ⟨t, _⟩ => (fun ⟨i, _⟩ => (t i).1, fun i => (t i).2)
          invFun := fun ⟨freePos, forsFn⟩ =>
            ⟨fun i =>
              if hi : i ∈ S then
                (ps (Classical.choose (huniq i hi)).1, forsFn i)
              else
                (freePos ⟨i, hi⟩, forsFn i),
              fun u v => by
                have hi : idx u v ∈ S := Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
                dsimp only
                rw [dif_pos hi]
                have hch := (Classical.choose_spec (huniq (idx u v) hi)).1
                have huv_eq : Classical.choose (huniq (idx u v) hi) = (u, v) := hinj hch
                rw [huv_eq]⟩
          left_inv := fun ⟨t, ht⟩ => by
            apply Subtype.ext; funext i
            by_cases hi : i ∈ S
            · simp only [dif_pos hi]
              have hch := (Classical.choose_spec (huniq i hi)).1
              have h1 := ht (Classical.choose (huniq i hi)).1 (Classical.choose (huniq i hi)).2
              rw [hch] at h1
              exact Prod.ext h1.symm rfl
            · simp only [dif_neg hi]
          right_inv := fun ⟨freePos, forsFn⟩ => by
            apply Prod.ext
            · funext ⟨i, hi⟩; simp [dif_neg hi]
            · funext i; by_cases hi : i ∈ S <;> simp [hi] }
    · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hcomp : Fintype.card {i : Fin n // i ∉ S} = n - c * j := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have : Fintype.card {i : Fin n // i ∈ S} = S.card := Fintype.card_coe S
        rw [this, hScard]
      rw [hcomp]
  have hden_eq :
      @Fintype.card (Fin n → TapeRow) _ = (2 ^ HT_HEIGHT) ^ n * (Fintype.card F) ^ n := by
    trans Fintype.card ((Fin n → Pos) × (Fin n → F))
    · exact Fintype.card_congr
        { toFun := fun t => (fun i => (t i).1, fun i => (t i).2)
          invFun := fun p i => (p.1 i, p.2 i)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hnum_eq, hden_eq]
  have hFne0 : ((Fintype.card F : ENNReal) ^ n) ≠ 0 := by
    apply pow_ne_zero
    have : 0 < Fintype.card F := Fintype.card_pos
    exact Nat.cast_ne_zero.mpr (ne_of_gt this)
  have hFnet : ((Fintype.card F : ENNReal) ^ n) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hPne0 : ((2 : ENNReal) ^ HT_HEIGHT) ^ (n - c * j) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (by norm_num))
  have hPnet : ((2 : ENNReal) ^ HT_HEIGHT) ^ (n - c * j) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.mul_div_mul_right _ _ hFne0 hFnet]
  have hsplit : ((2 : ENNReal) ^ HT_HEIGHT) ^ n =
      ((2 : ENNReal) ^ HT_HEIGHT) ^ (n - c * j) * ((2 : ENNReal) ^ HT_HEIGHT) ^ (c * j) := by
    rw [← pow_add, Nat.sub_add_cancel hS_le]
  rw [hsplit]
  calc ((2 : ENNReal) ^ HT_HEIGHT) ^ (n - c * j) /
        (((2 : ENNReal) ^ HT_HEIGHT) ^ (n - c * j) * ((2 : ENNReal) ^ HT_HEIGHT) ^ (c * j))
      = (((2 : ENNReal) ^ HT_HEIGHT) ^ (n - c * j) * 1) /
        (((2 : ENNReal) ^ HT_HEIGHT) ^ (n - c * j) * ((2 : ENNReal) ^ HT_HEIGHT) ^ (c * j)) := by rw [mul_one]
    _ = 1 / ((2 : ENNReal) ^ HT_HEIGHT) ^ (c * j) := ENNReal.mul_div_mul_left _ _ hPne0 hPnet

/-- Core multinomial occupancy tail bound:
for `n ≤ 2^40`, `j ≥ 1`, `c ≥ 1`, `Pr[(heavyBins j t).card ≥ c] ≤ μ_j^c / c!`. -/
theorem prob_heavyBins_ge_le {n : Nat} (hn : n ≤ LIFETIME) {j c : Nat} (hj : 1 ≤ j) (hc : 1 ≤ c) :
    Pr[fun t : Fin n → TapeRow => c ≤ (heavyBins j t).card | sampleTape n] ≤
      ((2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal)) ^ c /
        (Nat.factorial c : ENNReal) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hzero : ∀ t : Fin 0 → TapeRow, ¬ (c ≤ (heavyBins j t).card) := fun t hle => by
      have h1 := heavyBins_card_le j hj t
      omega
    have hpr : Pr[fun t : Fin 0 → TapeRow => c ≤ (heavyBins j t).card | sampleTape 0] = 0 := by
      rw [probEvent_eq_zero_iff]; intro t _ ht; exact hzero t ht
    rw [hpr]; exact zero_le
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let PSub : Finset (Finset Pos) := Finset.powersetCard c (Finset.univ : Finset Pos)
  let ISub : Finset (Finset (Fin n)) := Finset.powersetCard j (Finset.univ : Finset (Fin n))
  let AllT : Finset (Fin c → Finset (Fin n)) := Fintype.piFinset fun _ : Fin c => ISub
  let enumPos (S : Finset Pos) (u : Fin c) : Pos :=
    if h : S.card = c then (S.orderEmbOfFin h) u else ⟨0, by decide⟩
  let enumIdx (T : Finset (Fin n)) (v : Fin j) : Fin n :=
    if h : T.card = j then (T.orderEmbOfFin h) v else ⟨0, hn_pos⟩
  let W : Finset (Finset Pos × (Fin c → Finset (Fin n))) :=
    (PSub ×ˢ AllT).filter fun p =>
      Function.Injective (fun uv : Fin c × Fin j => enumIdx (p.2 uv.1) uv.2)
  have hcov : ∀ t : Fin n → TapeRow, c ≤ (heavyBins j t).card →
      ∃ w ∈ W, ∀ u v, (t (enumIdx (w.2 u) v)).1 = enumPos w.1 u := by
    intro t hcard
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
    have hSin : S ∈ PSub := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    have hT_ex : ∀ u : Fin c, ∃ T ∈ ISub, ∀ i ∈ T, (t i).1 = enumPos S u := by
      intro u
      have hu_mem : enumPos S u ∈ S := by
        dsimp only [enumPos]; rw [dif_pos hScard]; exact S.orderEmbOfFin_mem hScard u
      have hu_heavy : j ≤ occCount t (enumPos S u) :=
        (Finset.mem_filter.mp (hSsub hu_mem)).2
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hu_heavy
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, fun i hi => ?_⟩
      exact (Finset.mem_filter.mp (hTsub hi)).2
    choose Ts hTsin hTmatch using hT_ex
    have hmatch : ∀ u v, (t (enumIdx (Ts u) v)).1 = enumPos S u := by
      intro u v
      have hTc : (Ts u).card = j := (Finset.mem_powersetCard.mp (hTsin u)).2
      have hmem : enumIdx (Ts u) v ∈ Ts u := by
        dsimp only [enumIdx]; rw [dif_pos hTc]; exact (Ts u).orderEmbOfFin_mem hTc v
      exact hTmatch u _ hmem
    have hinj : Function.Injective (fun uv : Fin c × Fin j => enumIdx (Ts uv.1) uv.2) := by
      intro ⟨u1, v1⟩ ⟨u2, v2⟩ heq
      dsimp only at heq
      have hpos_eq : enumPos S u1 = enumPos S u2 := by
        rw [← hmatch u1 v1, ← hmatch u2 v2, heq]
      dsimp only [enumPos] at hpos_eq
      rw [dif_pos hScard, dif_pos hScard] at hpos_eq
      have hu : u1 = u2 := (S.orderEmbOfFin hScard).injective hpos_eq
      subst hu
      have hTc : (Ts u1).card = j := (Finset.mem_powersetCard.mp (hTsin u1)).2
      dsimp only [enumIdx] at heq
      rw [dif_pos hTc, dif_pos hTc] at heq
      have hv : v1 = v2 := ((Ts u1).orderEmbOfFin hTc).injective heq
      exact Prod.ext rfl hv
    have hmemW : (S, Ts) ∈ W := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hSin, ?_⟩, hinj⟩
      exact Fintype.mem_piFinset.mpr fun u => hTsin u
    exact ⟨(S, Ts), hmemW, hmatch⟩
  have hunion :
      Pr[fun t : Fin n → TapeRow => c ≤ (heavyBins j t).card | sampleTape n] ≤
      ∑ w ∈ W, Pr[fun t : Fin n → TapeRow => ∀ u v, (t (enumIdx (w.2 u) v)).1 = enumPos w.1 u | sampleTape n] := by
    have hle1 :
        Pr[fun t : Fin n → TapeRow => c ≤ (heavyBins j t).card | sampleTape n] ≤
        Pr[fun t : Fin n → TapeRow => ∃ w ∈ W, ∀ u v, (t (enumIdx (w.2 u) v)).1 = enumPos w.1 u | sampleTape n] :=
      probEvent_mono fun t _ ht => hcov t ht
    exact le_trans hle1 (probEvent_exists_le_sum (sampleTape n) W _)
  have hterm : ∀ w ∈ W,
      Pr[fun t : Fin n → TapeRow => ∀ u v, (t (enumIdx (w.2 u) v)).1 = enumPos w.1 u | sampleTape n] =
      1 / ((2 ^ HT_HEIGHT : ENNReal) ^ (c * j)) := fun w hw =>
    prob_match_witness (enumPos w.1) (fun u v => enumIdx (w.2 u) v) (Finset.mem_filter.mp hw).2
  have hWcard : W.card ≤ Nat.choose (2 ^ HT_HEIGHT) c * (Nat.choose n j) ^ c := by
    calc W.card
        ≤ (PSub ×ˢ AllT).card := Finset.card_filter_le _ _
      _ = PSub.card * AllT.card := Finset.card_product PSub AllT
      _ = Nat.choose (2 ^ HT_HEIGHT) c * (Nat.choose n j) ^ c := by
          have hP : PSub.card = Nat.choose (2 ^ HT_HEIGHT) c := by
            dsimp only [PSub]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          have hA : AllT.card = (Nat.choose n j) ^ c := by
            dsimp only [AllT, ISub]
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [hP, hA]
  calc Pr[fun t : Fin n → TapeRow => c ≤ (heavyBins j t).card | sampleTape n]
      ≤ ∑ w ∈ W, (1 / ((2 ^ HT_HEIGHT : ENNReal) ^ (c * j))) := by
        refine le_trans hunion (le_of_eq (Finset.sum_congr rfl hterm))
    _ = (W.card : ENNReal) / ((2 ^ HT_HEIGHT : ENNReal) ^ (c * j)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ((Nat.choose (2 ^ HT_HEIGHT) c * (Nat.choose n j) ^ c : Nat) : ENNReal) /
          ((2 ^ HT_HEIGHT : ENNReal) ^ (c * j)) :=
        ENNReal.div_le_div_right (Nat.cast_le.mpr hWcard) _
    _ ≤ ((2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal)) ^ c /
          (Nat.factorial c : ENNReal) := by
        -- Compare via Nat multiplication: `C(2^43, c) * C(n, j)^c * c! * (8^j * j!)^c ≤ (2^43)^c * (2^43)^(c*j)`
        have hch1 : Nat.choose (2 ^ HT_HEIGHT) c * Nat.factorial c ≤ (2 ^ HT_HEIGHT) ^ c :=
          choose_mul_factorial_le_pow (2 ^ HT_HEIGHT) c
        have hch2 : Nat.choose n j * (8 ^ j * Nat.factorial j) ≤ (2 ^ HT_HEIGHT) ^ j := by
          calc Nat.choose n j * (8 ^ j * Nat.factorial j)
              = (Nat.choose n j * Nat.factorial j) * 8 ^ j := by ring
            _ ≤ n ^ j * 8 ^ j := Nat.mul_le_mul_right _ (choose_mul_factorial_le_pow n j)
            _ ≤ (2 ^ 40) ^ j * 8 ^ j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn j)
            _ = (2 ^ 40 * 8) ^ j := (Nat.mul_pow _ _ _).symm
            _ = (2 ^ HT_HEIGHT) ^ j := by rw [show (2 ^ 40 * 8 : Nat) = 2 ^ HT_HEIGHT by decide]
        have hch2c : (Nat.choose n j) ^ c * (8 ^ j * Nat.factorial j) ^ c ≤ (2 ^ HT_HEIGHT) ^ (c * j) := by
          rw [← Nat.mul_pow, Nat.mul_comm c j, Nat.pow_mul]
          exact Nat.pow_le_pow_left hch2 c
        have hnat : (Nat.choose (2 ^ HT_HEIGHT) c * (Nat.choose n j) ^ c) *
            ((8 ^ j * Nat.factorial j) ^ c * Nat.factorial c) ≤
            (2 ^ HT_HEIGHT) ^ c * (2 ^ HT_HEIGHT) ^ (c * j) := by
          calc (Nat.choose (2 ^ HT_HEIGHT) c * (Nat.choose n j) ^ c) *
                ((8 ^ j * Nat.factorial j) ^ c * Nat.factorial c)
              = (Nat.choose (2 ^ HT_HEIGHT) c * Nat.factorial c) *
                ((Nat.choose n j) ^ c * (8 ^ j * Nat.factorial j) ^ c) := by ring
            _ ≤ (2 ^ HT_HEIGHT) ^ c * (2 ^ HT_HEIGHT) ^ (c * j) := Nat.mul_le_mul hch1 hch2c
        have hd1_ne0 : ((2 : ENNReal) ^ HT_HEIGHT) ^ (c * j) ≠ 0 :=
          pow_ne_zero _ (pow_ne_zero _ (by norm_num))
        have hd1_net : ((2 : ENNReal) ^ HT_HEIGHT) ^ (c * j) ≠ ⊤ :=
          ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))
        have h8j_ne0 : ((8 ^ j * Nat.factorial j : Nat) : ENNReal) ^ c ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero j)))
        have h8j_net : ((8 ^ j * Nat.factorial j : Nat) : ENNReal) ^ c ≠ ⊤ :=
          ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
        have hfc_ne0 : (Nat.factorial c : ENNReal) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
        have hfc_net : (Nat.factorial c : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [ennreal_div_pow, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul]
        -- Rewrite RHS as `(2^43)^c / ((8^j * j!)^c * c!)`
        have hrhs : (Nat.factorial c : ENNReal)⁻¹ *
            ((((8 ^ j * Nat.factorial j : Nat) : ENNReal) ^ c)⁻¹ * ((2 : ENNReal) ^ HT_HEIGHT) ^ c) =
            ((2 : ENNReal) ^ HT_HEIGHT) ^ c /
              (((8 ^ j * Nat.factorial j : Nat) : ENNReal) ^ c * (Nat.factorial c : ENNReal)) := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl h8j_ne0) (Or.inl h8j_net)]
          ring
        rw [hrhs, ← ENNReal.div_eq_inv_mul,
          ennreal_div_le_div_iff hd1_ne0 hd1_net (mul_ne_zero h8j_ne0 hfc_ne0) (ENNReal.mul_ne_top h8j_net hfc_net)]
        have hcast := Nat.cast_le (α := ENNReal).mpr hnat
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast

/-- First-moment bound for any single level `j ≥ 1`: `E[(heavyBins j t).card] ≤ μ_j`. -/
theorem expected_heavyBins_le {n : Nat} (hn : n ≤ LIFETIME) {j : Nat} (_hj : 1 ≤ j) :
    expectedValue (sampleTape n) (fun t => ((heavyBins j t).card : ENNReal)) ≤
      (2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal) := by
  classical
  have hsum : ∀ t : Fin n → TapeRow,
      ((heavyBins j t).card : ENNReal) =
        ∑ p : Pos, if j ≤ occCount t p then (1 : ENNReal) else 0 := by
    intro t
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  simp_rw [hsum]
  rw [expectedValue_finset_sum]
  -- Each position `p` has `Pr[j ≤ occCount t p] ≤ C(n, j) / (2^43)^j ≤ 1 / (8^j * j!)`
  have hpos : ∀ p : Pos,
      expectedValue (sampleTape n) (fun t => if j ≤ occCount t p then (1 : ENNReal) else 0) ≤
        1 / ((8 ^ j * Nat.factorial j : Nat) : ENNReal) := by
    intro p
    rw [expectedValue_ite_one]
    let ISub := Finset.powersetCard j (Finset.univ : Finset (Fin n))
    have hcov : ∀ t : Fin n → TapeRow, j ≤ occCount t p →
        ∃ T ∈ ISub, ∀ i ∈ T, (t i).1 = p := by
      intro t hle
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
        fun i hi => (Finset.mem_filter.mp (hTsub hi)).2⟩
    have hle1 : Pr[fun t : Fin n → TapeRow => j ≤ occCount t p | sampleTape n] ≤
        ∑ T ∈ ISub, Pr[fun t : Fin n → TapeRow => ∀ i ∈ T, (t i).1 = p | sampleTape n] :=
      le_trans (probEvent_mono fun t _ ht => hcov t ht) (probEvent_exists_le_sum (sampleTape n) ISub _)
    have hTprob : ∀ T ∈ ISub,
        Pr[fun t : Fin n → TapeRow => ∀ i ∈ T, (t i).1 = p | sampleTape n] =
          1 / ((2 ^ HT_HEIGHT : ENNReal) ^ j) := by
      intro T hT
      have hTcard : T.card = j := (Finset.mem_powersetCard.mp hT).2
      have heq_ev : (fun t : Fin n → TapeRow => ∀ i ∈ T, (t i).1 = p) =
          (fun t : Fin n → TapeRow => ∀ (u : Fin 1) (v : Fin j),
            (t ((T.orderEmbOfFin hTcard) v)).1 = (fun _ : Fin 1 => p) u) := by
        funext t; apply propext; constructor
        · intro h _ v; exact h _ (T.orderEmbOfFin_mem hTcard v)
        · intro h i hi
          have hmem : i ∈ Set.range (T.orderEmbOfFin hTcard) := by
            rw [Finset.range_orderEmbOfFin]; exact hi
          obtain ⟨v, hv⟩ := hmem
          have := h ⟨0, by decide⟩ v
          simpa [hv] using this
      rw [heq_ev]
      have hinj : Function.Injective (fun uv : Fin 1 × Fin j => ((T.orderEmbOfFin hTcard) uv.2 : Fin n)) := by
        intro ⟨u1, v1⟩ ⟨u2, v2⟩ heq
        have hu : u1 = u2 := Subsingleton.elim u1 u2
        have hv : v1 = v2 := (T.orderEmbOfFin hTcard).injective heq
        exact Prod.ext hu hv
      simpa only [Nat.one_mul] using prob_match_witness (fun _ : Fin 1 => p) (fun _ v => (T.orderEmbOfFin hTcard) v) hinj
    calc Pr[fun t : Fin n → TapeRow => j ≤ occCount t p | sampleTape n]
        ≤ ∑ _T ∈ ISub, (1 / ((2 ^ HT_HEIGHT : ENNReal) ^ j)) :=
          le_trans hle1 (le_of_eq (Finset.sum_congr rfl hTprob))
      _ = (Nat.choose n j : ENNReal) / ((2 ^ HT_HEIGHT : ENNReal) ^ j) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          simp [ISub, Finset.card_powersetCard]
      _ ≤ 1 / ((8 ^ j * Nat.factorial j : Nat) : ENNReal) := binom_term_le_inv n j hn
  calc ∑ p : Pos, expectedValue (sampleTape n) (fun t => if j ≤ occCount t p then (1 : ENNReal) else 0)
      ≤ ∑ _p : Pos, (1 / ((8 ^ j * Nat.factorial j : Nat) : ENNReal)) :=
        Finset.sum_le_sum fun p _ => hpos p
    _ = (2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
          Nat.cast_pow, Nat.cast_ofNat]

/-! ### Exact caps for levels `1 .. 28` and expected excess bound `≤ 1 / 2^256` -/

def levelCap : Nat → Nat
  | 1 => 2 ^ 40
  | 2 => 274877906945
  | 3 => 11453246123
  | 4 => 357913942
  | 5 => 8947849
  | 6 => 186414
  | 7 => 3329
  | 8 => 500
  | 9 => 100
  | 10 => 25
  | 11 => 14
  | 12 => 10
  | 13 => 8
  | 14 => 6
  | 15 => 5
  | 16 => 5
  | 17 => 4
  | 18 => 4
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 3
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | _ => 0

def levelBits : Nat → Nat
  | 9 => 2
  | 10 => 8
  | 11 => 15
  | 12 => 21
  | 13 => 28
  | 14 => 35
  | 15 => 42
  | 16 => 49
  | 17 => 56
  | 18 => 63
  | 19 => 70
  | 20 => 78
  | 21 => 85
  | 22 => 92
  | 23 => 100
  | 24 => 108
  | 25 => 115
  | 26 => 123
  | 27 => 131
  | 28 => 138
  | _ => 0

theorem sum_levelCaps_le :
    (∑ j ∈ Finset.Icc 1 28, occWeight j * levelCap j) ≤ 2 ^ 49 := by
  decide

/-- Elementary Stirling-free bound: for any `x ≥ 0` and `c : Nat`, `(x : ℝ)^c / c! ≤ Real.exp x`. -/
private theorem pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (c : Nat) :
    x ^ c / (Nat.factorial c : ℝ) ≤ Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hnn : ∀ k : Nat, 0 ≤ x ^ k / (Nat.factorial k : ℝ) := fun k => by positivity
  have hsum : Summable (fun k : Nat => x ^ k / (Nat.factorial k : ℝ)) := by
    have := Real.summable_pow_div_factorial x
    exact this
  exact hsum.le_tsum c (fun k _ => hnn k)

/-- For `c ≥ 4 * μ` and `c ≥ 500`, `μ^c / c! ≤ 1 / 2^200`. -/
private theorem poisson_tail_large {μ : ℝ} (hμ0 : 0 ≤ μ) {c : Nat}
    (hc500 : 500 ≤ c) (hc4 : 4 * μ ≤ (c : ℝ)) :
    μ ^ c / (Nat.factorial c : ℝ) ≤ 1 / (2 : ℝ) ^ 200 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hst : (c : ℝ) ^ c / (Nat.factorial c : ℝ) ≤ Real.exp (c : ℝ) :=
    pow_div_factorial_le_exp (le_of_lt hc_pos) c
  have he_lt : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; linarith
  have hfact_ge : ((c : ℝ) / 3) ^ c ≤ (Nat.factorial c : ℝ) := by
    have h1 : (c : ℝ) ^ c ≤ (Nat.factorial c : ℝ) * Real.exp (c : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hst; linarith
    have h2 : Real.exp (c : ℝ) ≤ 3 ^ c := by
      rw [show (c : ℝ) = (c : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he_lt) c
    have h3 : (c : ℝ) ^ c ≤ (Nat.factorial c : ℝ) * 3 ^ c :=
      le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact h3
  have hquot : μ ^ c / (Nat.factorial c : ℝ) ≤ (3 / 4 : ℝ) ^ c := by
    rw [div_le_iff₀ (by positivity)]
    calc μ ^ c
        = (3 / 4 : ℝ) ^ c * (4 * μ / 3) ^ c := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (3 / 4 : ℝ) ^ c * ((c : ℝ) / 3) ^ c := by
          gcongr
      _ ≤ (3 / 4 : ℝ) ^ c * (Nat.factorial c : ℝ) := by
          gcongr
  have h500 : (3 / 4 : ℝ) ^ 500 ≤ 1 / (2 : ℝ) ^ 200 := by
    have h5 : (3 / 4 : ℝ) ^ 5 ≤ 1 / (2 : ℝ) ^ 2 := by norm_num
    have h100 := pow_le_pow_left₀ (by positivity) h5 100
    rw [← pow_mul, one_div_pow, ← pow_mul] at h100
    simpa only [show 5 * 100 = 500 by decide, show 2 * 100 = 200 by decide] using h100
  have hmono : (3 / 4 : ℝ) ^ c ≤ (3 / 4 : ℝ) ^ 500 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hc500
  exact le_trans hquot (le_trans hmono h500)

/-- For every level `j ∈ [2, 28]`, `μ_j^(levelCap j) / (levelCap j)! ≤ 1 / 2^200`. -/
theorem level_tail_le_inv_200 {j : Nat} (hj2 : 2 ≤ j) (hj28 : j ≤ 28) :
    ((2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal)) ^ (levelCap j) /
      (Nat.factorial (levelCap j) : ENNReal) ≤ 1 / (2 : ENNReal) ^ 200 := by
  by_cases hj8 : j ≤ 8
  · -- Large `cap(j) ≥ 500` and `4 * μ_j ≤ cap(j)`
    have hcond : 500 ≤ levelCap j ∧ 4 * 2 ^ HT_HEIGHT ≤ levelCap j * (8 ^ j * Nat.factorial j) := by
      interval_cases j <;> decide
    set μ : ℝ := (2 ^ HT_HEIGHT : ℝ) / ((8 ^ j * Nat.factorial j : Nat) : ℝ)
    have hμ0 : 0 ≤ μ := by positivity
    have hc4 : 4 * μ ≤ (levelCap j : ℝ) := by
      dsimp only [μ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hcast := Nat.cast_le (α := ℝ).mpr hcond.2
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hr := poisson_tail_large hμ0 hcond.1 hc4
    have hlhs : ((2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal)) ^ (levelCap j) /
        (Nat.factorial (levelCap j) : ENNReal) =
        ENNReal.ofReal (μ ^ (levelCap j) / (Nat.factorial (levelCap j) : ℝ)) := by
      have hμ_eq : (2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal) = ENNReal.ofReal μ := by
        dsimp only [μ]
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
      rw [hμ_eq, ← ENNReal.ofReal_pow hμ0, ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_natCast]
    have hrhs : (1 : ENNReal) / 2 ^ 200 = ENNReal.ofReal (1 / (2 : ℝ) ^ 200) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [hlhs, hrhs]
    exact ENNReal.ofReal_le_ofReal hr
  · -- Small `μ_j ≤ 1 / 2^(levelBits j)` with `levelBits j * levelCap j ≥ 200` (drop `c! ≥ 1`!)
    have hbits : 2 ^ (HT_HEIGHT + levelBits j) ≤ 8 ^ j * Nat.factorial j ∧
        200 ≤ levelBits j * levelCap j := by
      interval_cases j <;> decide
    have hmu_le : (2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal) ≤
        1 / (2 : ENNReal) ^ (levelBits j) := by
      have hd1_ne0 : ((8 ^ j * Nat.factorial j : Nat) : ENNReal) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero j))
      have hd1_net : ((8 ^ j * Nat.factorial j : Nat) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hd2_ne0 : (2 : ENNReal) ^ (levelBits j) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hd2_net : (2 : ENNReal) ^ (levelBits j) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      rw [ennreal_div_le_div_iff hd1_ne0 hd1_net hd2_ne0 hd2_net, one_mul, ← pow_add]
      have hcast := Nat.cast_le (α := ENNReal).mpr hbits.1
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hfact1 : (1 : ENNReal) ≤ (Nat.factorial (levelCap j) : ENNReal) :=
      Nat.one_le_cast.mpr (Nat.factorial_pos _)
    calc ((2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal)) ^ (levelCap j) /
          (Nat.factorial (levelCap j) : ENNReal)
        ≤ ((2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal)) ^ (levelCap j) / 1 :=
          ENNReal.div_le_div_left hfact1 _
      _ = ((2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal)) ^ (levelCap j) :=
          div_one _
      _ ≤ (1 / (2 : ENNReal) ^ (levelBits j)) ^ (levelCap j) := pow_le_pow_left' hmu_le _
      _ = 1 / (2 : ENNReal) ^ (levelBits j * levelCap j) := by
          rw [ennreal_div_pow, one_pow, pow_mul]
      _ ≤ 1 / (2 : ENNReal) ^ 200 := by
          apply ENNReal.div_le_div_left
          exact pow_le_pow_right₀ (by norm_num) hbits.2

/-- Geometric tail for large levels `j ≥ 29`: `(29 + r)^9 * 2^43 * (2^100 * 2^r) ≤ 8^(29+r) * (29+r)!`. -/
private theorem large_level_step (r : Nat) :
    (29 + r) ^ FORS_TREES * 2 ^ HT_HEIGHT * (2 ^ 100 * 2 ^ r) ≤
      8 ^ (29 + r) * Nat.factorial (29 + r) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hpow2 : (29 + r + 1) ^ 9 ≤ 2 * (29 + r) ^ 9 := by
      have h1 : 29 * (29 + r + 1) ≤ 30 * (29 + r) := by omega
      have h2 : (29 * (29 + r + 1)) ^ 9 ≤ (30 * (29 + r)) ^ 9 := Nat.pow_le_pow_left h1 9
      rw [Nat.mul_pow, Nat.mul_pow] at h2
      have h30 : 30 ^ 9 ≤ 2 * 29 ^ 9 := by decide
      have h3 : 29 ^ 9 * (29 + r + 1) ^ 9 ≤ 29 ^ 9 * (2 * (29 + r) ^ 9) :=
        le_trans h2 (by calc 30 ^ 9 * (29 + r) ^ 9 ≤ (2 * 29 ^ 9) * (29 + r) ^ 9 := Nat.mul_le_mul_right _ h30
          _ = 29 ^ 9 * (2 * (29 + r) ^ 9) := by ring)
      exact Nat.le_of_mul_le_mul_left h3 (by decide)
    dsimp only [FORS_TREES] at ih ⊢
    calc (29 + (r + 1)) ^ 9 * 2 ^ HT_HEIGHT * (2 ^ 100 * 2 ^ (r + 1))
        = (29 + r + 1) ^ 9 * 2 ^ HT_HEIGHT * (2 ^ 100 * (2 ^ r * 2)) := by
          rw [show 29 + (r + 1) = 29 + r + 1 by omega, Nat.pow_succ (n := 2) (m := r)]
      _ ≤ (2 * (29 + r) ^ 9) * 2 ^ HT_HEIGHT * (2 ^ 100 * (2 ^ r * 2)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow2)
      _ = 4 * ((29 + r) ^ 9 * 2 ^ HT_HEIGHT * (2 ^ 100 * 2 ^ r)) := by ring
      _ ≤ 4 * (8 ^ (29 + r) * Nat.factorial (29 + r)) := Nat.mul_le_mul_left 4 ih
      _ ≤ (8 * (29 + r + 1)) * (8 ^ (29 + r) * Nat.factorial (29 + r)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 8 ^ (29 + (r + 1)) * Nat.factorial (29 + (r + 1)) := by
          rw [show 29 + (r + 1) = (29 + r) + 1 by omega, Nat.pow_succ, Nat.factorial_succ]
          ring

/-- Main expected surplus concentration bound: for any `n ≤ LIFETIME = 2^40`,
`E[surplus t | sampleTape n] ≤ 1 / 2^256`. -/
theorem expected_surplus_le {n : Nat} (hn : n ≤ LIFETIME) :
    expectedValue (sampleTape n) surplus ≤ 1 / (2 : ENNReal) ^ 256 := by
  classical
  -- Pointwise decomposition of `clippedSum t` into small levels `2..28` and large levels `29..28+n`
  have hclip : ∀ t : Fin n → TapeRow,
      clippedSum t ≤
        (∑ j ∈ Finset.Icc 2 28, occWeight j * ((heavyBins j t).card - levelCap j)) +
        ∑ r ∈ Finset.range n, occWeight (29 + r) * (heavyBins (29 + r) t).card := by
    intro t
    unfold clippedSum
    rw [sum_occCount_pow_eq t (28 + n) (by omega)]
    have hsplit : Finset.Icc 1 (28 + n) = Finset.Icc 1 28 ∪ Finset.Icc 29 (28 + n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 28) (Finset.Icc 29 (28 + n)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    -- Level 1 has `(heavyBins 1 t).card ≤ n ≤ 2^40 = levelCap 1`, so excess is 0
    have h1_zero : (heavyBins 1 t).card - levelCap 1 = 0 := by
      have h1 := heavyBins_one_card_le t
      have hlc1 : levelCap 1 = 2 ^ 40 := rfl
      rw [hlc1]
      dsimp [LIFETIME] at hn
      omega
    have hsmall :
        (∑ j ∈ Finset.Icc 1 28, occWeight j * (heavyBins j t).card) ≤
        (∑ j ∈ Finset.Icc 1 28, occWeight j * levelCap j) +
        (∑ j ∈ Finset.Icc 2 28, occWeight j * ((heavyBins j t).card - levelCap j)) := by
      have h128 : Finset.Icc 1 28 = insert 1 (Finset.Icc 2 28) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hle_all :
          (∑ j ∈ Finset.Icc 1 28, occWeight j * (heavyBins j t).card) ≤
          (∑ j ∈ Finset.Icc 1 28, occWeight j * levelCap j) +
          (∑ j ∈ Finset.Icc 1 28, occWeight j * ((heavyBins j t).card - levelCap j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ le_add_tsub
      have hdrop1 :
          (∑ j ∈ Finset.Icc 1 28, occWeight j * ((heavyBins j t).card - levelCap j)) =
          ∑ j ∈ Finset.Icc 2 28, occWeight j * ((heavyBins j t).card - levelCap j) := by
        rw [h128, Finset.sum_insert (by simp), h1_zero, Nat.mul_zero, Nat.zero_add]
      rwa [hdrop1] at hle_all
    have htail_eq :
        (∑ j ∈ Finset.Icc 29 (28 + n), occWeight j * (heavyBins j t).card) =
        ∑ r ∈ Finset.range n, occWeight (29 + r) * (heavyBins (29 + r) t).card := by
      symm
      refine Finset.sum_bij (fun r _ => 29 + r)
        (fun r hr => by simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h => by omega)
        (fun j hj => by
          simp only [Finset.mem_Icc] at hj
          exact ⟨j - 29, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ => rfl)
    rw [htail_eq]
    have hcaps := sum_levelCaps_le
    omega
  -- Bound expectation of `clippedSum t`
  have hexp_clip : expectedValue (sampleTape n) (fun t => (clippedSum t : ENNReal)) ≤ 1 / (2 : ENNReal) ^ 79 := by
    have hle1 : expectedValue (sampleTape n) (fun t => (clippedSum t : ENNReal)) ≤
        (∑ j ∈ Finset.Icc 2 28, (occWeight j : ENNReal) *
          expectedValue (sampleTape n) (fun t => (((heavyBins j t).card - levelCap j : Nat) : ENNReal))) +
        ∑ r ∈ Finset.range n, (occWeight (29 + r) : ENNReal) *
          expectedValue (sampleTape n) (fun t => ((heavyBins (29 + r) t).card : ENNReal)) := by
      have hmono : expectedValue (sampleTape n) (fun t => (clippedSum t : ENNReal)) ≤
          expectedValue (sampleTape n) (fun t =>
            (∑ j ∈ Finset.Icc 2 28, (occWeight j : ENNReal) * (((heavyBins j t).card - levelCap j : Nat) : ENNReal)) +
            ∑ r ∈ Finset.range n, (occWeight (29 + r) : ENNReal) * ((heavyBins (29 + r) t).card : ENNReal)) := by
        refine expectedValue_mono _ fun t => ?_
        have hc := Nat.cast_le (α := ENNReal).mpr (hclip t)
        simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] using hc
      refine le_trans hmono ?_
      rw [expectedValue_add, expectedValue_finset_sum, expectedValue_finset_sum]
      simp_rw [expectedValue_mul_left_const]
      exact le_rfl
    -- Bound each small level `j ∈ [2, 28]`
    have hsmall_term : ∀ j ∈ Finset.Icc 2 28,
        (occWeight j : ENNReal) *
          expectedValue (sampleTape n) (fun t => (((heavyBins j t).card - levelCap j : Nat) : ENNReal)) ≤
        1 / (2 : ENNReal) ^ 110 := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj2, hj28⟩
      have hcap_pos : 1 ≤ levelCap j := by interval_cases j <;> decide
      have hpt : ∀ t : Fin n → TapeRow,
          (((heavyBins j t).card - levelCap j : Nat) : ENNReal) ≤
          (2 : ENNReal) ^ 40 * (if levelCap j ≤ (heavyBins j t).card then 1 else 0) := by
        intro t
        by_cases hge : levelCap j ≤ (heavyBins j t).card
        · rw [if_pos hge, mul_one]
          have hle_n : (heavyBins j t).card - levelCap j ≤ 2 ^ 40 := by
            have := heavyBins_card_le j (by omega) t
            dsimp [LIFETIME] at hn
            omega
          have hcast := Nat.cast_le (α := ENNReal).mpr hle_n
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
        · rw [if_neg hge, mul_zero]
          have h0 : (heavyBins j t).card - levelCap j = 0 := by omega
          rw [h0]; simp
      have hexp_j : expectedValue (sampleTape n) (fun t => (((heavyBins j t).card - levelCap j : Nat) : ENNReal)) ≤
          (2 : ENNReal) ^ 40 * (1 / (2 : ENNReal) ^ 200) := by
        calc expectedValue (sampleTape n) (fun t => (((heavyBins j t).card - levelCap j : Nat) : ENNReal))
            ≤ expectedValue (sampleTape n) (fun t =>
                (2 : ENNReal) ^ 40 * (if levelCap j ≤ (heavyBins j t).card then 1 else 0)) :=
              expectedValue_mono _ hpt
          _ = (2 : ENNReal) ^ 40 * Pr[fun t : Fin n → TapeRow => levelCap j ≤ (heavyBins j t).card | sampleTape n] := by
              rw [expectedValue_mul_left_const, expectedValue_ite_one]
          _ ≤ (2 : ENNReal) ^ 40 *
                (((2 ^ HT_HEIGHT : ENNReal) / ((8 ^ j * Nat.factorial j : Nat) : ENNReal)) ^ (levelCap j) /
                  (Nat.factorial (levelCap j) : ENNReal)) :=
              mul_le_mul_right (prob_heavyBins_ge_le hn (by omega) hcap_pos) _
          _ ≤ (2 : ENNReal) ^ 40 * (1 / (2 : ENNReal) ^ 200) :=
              mul_le_mul_right (level_tail_le_inv_200 hj2 hj28) _
      have hw_le : occWeight j ≤ 2 ^ 50 := by
        have h1 : occWeight j ≤ j ^ 9 := Nat.sub_le _ _
        have h2 : j ^ 9 ≤ 28 ^ 9 := Nat.pow_le_pow_left hj28 9
        have h3 : 28 ^ 9 ≤ 2 ^ 50 := by decide
        omega
      have hw_cast : (occWeight j : ENNReal) ≤ (2 : ENNReal) ^ 50 := by
        have h := Nat.cast_le (α := ENNReal).mpr hw_le
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      calc (occWeight j : ENNReal) *
            expectedValue (sampleTape n) (fun t => (((heavyBins j t).card - levelCap j : Nat) : ENNReal))
          ≤ (2 : ENNReal) ^ 50 * ((2 : ENNReal) ^ 40 * (1 / (2 : ENNReal) ^ 200)) :=
            mul_le_mul' hw_cast hexp_j
        _ = 1 / (2 : ENNReal) ^ 110 := by
            have h200 : (2 : ENNReal) ^ 200 = (2 ^ 50 * 2 ^ 40) * 2 ^ 110 := by
              rw [← pow_add, ← pow_add]
            rw [h200, ← mul_assoc, one_div, one_div,
              ENNReal.mul_inv (Or.inl (mul_ne_zero (pow_ne_zero 50 (by norm_num)) (pow_ne_zero 40 (by norm_num))))
                (Or.inl (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.pow_ne_top (by norm_num)))),
              ← mul_assoc,
              ENNReal.mul_inv_cancel (mul_ne_zero (pow_ne_zero 50 (by norm_num)) (pow_ne_zero 40 (by norm_num)))
                (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.pow_ne_top (by norm_num))),
              one_mul]
    have hsmall_sum :
        (∑ j ∈ Finset.Icc 2 28, (occWeight j : ENNReal) *
          expectedValue (sampleTape n) (fun t => (((heavyBins j t).card - levelCap j : Nat) : ENNReal))) ≤
        1 / (2 : ENNReal) ^ 80 := by
      calc ∑ j ∈ Finset.Icc 2 28, _
          ≤ ∑ _j ∈ Finset.Icc 2 28, (1 / (2 : ENNReal) ^ 110) := Finset.sum_le_sum hsmall_term
        _ = (27 : ENNReal) * (1 / (2 : ENNReal) ^ 110) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num
        _ ≤ (2 : ENNReal) ^ 30 * (1 / (2 : ENNReal) ^ 110) :=
            mul_le_mul_left (by norm_num) _
        _ = 1 / (2 : ENNReal) ^ 80 := by
            have h110 : (2 : ENNReal) ^ 110 = 2 ^ 30 * 2 ^ 80 := by rw [← pow_add]
            rw [h110, one_div, one_div,
              ENNReal.mul_inv (Or.inl (pow_ne_zero 30 (by norm_num))) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
              ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero 30 (by norm_num)) (ENNReal.pow_ne_top (by norm_num)),
              one_mul]
    -- Bound large levels `29 + r` (`r < n`)
    have hlarge_term : ∀ r : Nat,
        (occWeight (29 + r) : ENNReal) *
          expectedValue (sampleTape n) (fun t => ((heavyBins (29 + r) t).card : ENNReal)) ≤
        (1 / (2 : ENNReal) ^ 100) * ((2 : ENNReal)⁻¹) ^ r := by
      intro r
      have h1 := expected_heavyBins_le hn (j := 29 + r) (by omega)
      have hw : occWeight (29 + r) ≤ (29 + r) ^ FORS_TREES := Nat.sub_le _ _
      have hstep := large_level_step r
      calc (occWeight (29 + r) : ENNReal) *
            expectedValue (sampleTape n) (fun t => ((heavyBins (29 + r) t).card : ENNReal))
          ≤ (((29 + r) ^ FORS_TREES : Nat) : ENNReal) *
              ((2 ^ HT_HEIGHT : ENNReal) / ((8 ^ (29 + r) * Nat.factorial (29 + r) : Nat) : ENNReal)) :=
            mul_le_mul' (Nat.cast_le.mpr hw) h1
        _ = (((29 + r) ^ FORS_TREES * 2 ^ HT_HEIGHT : Nat) : ENNReal) /
              ((8 ^ (29 + r) * Nat.factorial (29 + r) : Nat) : ENNReal) := by
            rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
            congr 1
            simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ 1 / ((2 : ENNReal) ^ 100 * (2 : ENNReal) ^ r) := by
            have hd1_ne0 : ((8 ^ (29 + r) * Nat.factorial (29 + r) : Nat) : ENNReal) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero _))
            have hd1_net : ((8 ^ (29 + r) * Nat.factorial (29 + r) : Nat) : ENNReal) ≠ ⊤ :=
              ENNReal.natCast_ne_top _
            have hd2_ne0 : (2 : ENNReal) ^ 100 * (2 : ENNReal) ^ r ≠ 0 :=
              mul_ne_zero (pow_ne_zero 100 (by norm_num)) (pow_ne_zero r (by norm_num))
            have hd2_net : (2 : ENNReal) ^ 100 * (2 : ENNReal) ^ r ≠ ⊤ :=
              ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
            rw [ennreal_div_le_div_iff hd1_ne0 hd1_net hd2_ne0 hd2_net, one_mul]
            have hcast := Nat.cast_le (α := ENNReal).mpr hstep
            simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
        _ = (1 / (2 : ENNReal) ^ 100) * ((2 : ENNReal)⁻¹) ^ r := by
            rw [one_div, one_div, ENNReal.mul_inv (Or.inl (pow_ne_zero 100 (by norm_num)))
              (Or.inl (ENNReal.pow_ne_top (by norm_num))), ENNReal.inv_pow (a := 2) (n := r)]
    have hlarge_sum :
        (∑ r ∈ Finset.range n, (occWeight (29 + r) : ENNReal) *
          expectedValue (sampleTape n) (fun t => ((heavyBins (29 + r) t).card : ENNReal))) ≤
        1 / (2 : ENNReal) ^ 80 := by
      calc ∑ r ∈ Finset.range n, _
          ≤ ∑ r ∈ Finset.range n, (1 / (2 : ENNReal) ^ 100) * ((2 : ENNReal)⁻¹) ^ r :=
            Finset.sum_le_sum fun r _ => hlarge_term r
        _ = (1 / (2 : ENNReal) ^ 100) * ∑ r ∈ Finset.range n, ((2 : ENNReal)⁻¹) ^ r :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (2 : ENNReal) ^ 100) * ∑' r : Nat, ((2 : ENNReal)⁻¹) ^ r :=
            mul_le_mul_right (ENNReal.sum_le_tsum _) _
        _ = (1 / (2 : ENNReal) ^ 100) * 2 := by
            rw [ENNReal.tsum_geometric]
            have hhalf : (1 - (2 : ENNReal)⁻¹)⁻¹ = 2 := by
              have h1 : (1 : ENNReal) - (2 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
                rw [ENNReal.sub_eq_of_eq_add (by finiteness)]
                rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
              rw [h1, inv_inv]
            rw [hhalf]
        _ ≤ 1 / (2 : ENNReal) ^ 80 := by
            have h100 : (2 : ENNReal) ^ 100 = 2 ^ 20 * 2 ^ 80 := by rw [← pow_add]
            rw [h100, one_div, one_div,
              ENNReal.mul_inv (Or.inl (pow_ne_zero 20 (by norm_num))) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
              mul_right_comm]
            have h2le : ((2 : ENNReal) ^ 20)⁻¹ * 2 ≤ 1 := by
              rw [mul_comm, ← div_eq_mul_inv]
              exact ENNReal.div_le_of_le_mul (by norm_num)
            simpa only [one_mul] using mul_le_mul_left h2le (((2 : ENNReal) ^ 80)⁻¹)
    calc expectedValue (sampleTape n) (fun t => (clippedSum t : ENNReal))
        ≤ 1 / (2 : ENNReal) ^ 80 + 1 / (2 : ENNReal) ^ 80 :=
          le_trans hle1 (add_le_add hsmall_sum hlarge_sum)
      _ = 1 / (2 : ENNReal) ^ 79 := by
          have h80 : (2 : ENNReal) ^ 80 = 2 * 2 ^ 79 := by rw [pow_succ']
          rw [h80, ← two_mul, one_div, one_div,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  -- Divide by `2^177`: `(1 / 2^79) / 2^177 = 1 / 2^256`
  have hsurp : expectedValue (sampleTape n) surplus =
      expectedValue (sampleTape n) (fun t => (clippedSum t : ENNReal)) * ((2 : ENNReal) ^ 177)⁻¹ := by
    unfold surplus
    simp_rw [div_eq_mul_inv]
    rw [expectedValue_mul_const]
  rw [hsurp]
  calc expectedValue (sampleTape n) (fun t => (clippedSum t : ENNReal)) * ((2 : ENNReal) ^ 177)⁻¹
      ≤ (1 / (2 : ENNReal) ^ 79) * ((2 : ENNReal) ^ 177)⁻¹ := mul_le_mul_left hexp_clip _
    _ = 1 / (2 : ENNReal) ^ 256 := by
        have h256 : (2 : ENNReal) ^ 256 = 2 ^ 79 * 2 ^ 177 := by rw [← pow_add]
        rw [h256, one_div, one_div,
          ENNReal.mul_inv (Or.inl (pow_ne_zero 79 (by norm_num))) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]

/-! ### Adaptive transcript allocation bound (works for any tape-dependent `< Q` query trace) -/

theorem adaptive_rate_budget {n Q : Nat} (hn : n ≤ LIFETIME) (hQ1 : 1 ≤ Q) (hQmax : Q ≤ 2 ^ 127)
    {α : Type} (law : (Fin n → TapeRow) → ProbComp α) (qs : α → List Query)
    (rate : (Fin n → TapeRow) → Query → ENNReal)
    (hrate : ∀ t q, rate t q ≤ 1 / (2 : ENNReal) ^ 127 + surplus t)
    (hlen : ∀ t a, a ∈ support (law t) → (qs a).length < Q) :
    expectedValue (sampleTape n) (fun t =>
      expectedValue (law t) (fun a => ((qs a).map (rate t)).sum)) ≤
      (Q : ENNReal) / 2 ^ 127 := by
  have hinner : ∀ t : Fin n → TapeRow,
      expectedValue (law t) (fun a => ((qs a).map (rate t)).sum) ≤
        ((Q - 1 : Nat) : ENNReal) / 2 ^ 127 + (Q : ENNReal) * surplus t := by
    intro t
    apply expectedValue_le_of_support
    intro a ha
    have hlt := hlen t a ha
    have hsum : ∀ l : List Query,
        (l.map (rate t)).sum ≤ (l.length : ENNReal) * (1 / (2 : ENNReal) ^ 127 + surplus t) := by
      intro l
      induction l with
      | nil => simp
      | cons q l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul]
        exact (add_le_add (hrate t q) ih).trans_eq (add_comm _ _)
    refine le_trans (hsum (qs a)) ?_
    rw [mul_add, mul_one_div]
    have hl1 : ((qs a).length : ENNReal) ≤ ((Q - 1 : Nat) : ENNReal) := by
      exact_mod_cast (by omega : (qs a).length ≤ Q - 1)
    have hl2 : ((qs a).length : ENNReal) ≤ (Q : ENNReal) := by
      exact_mod_cast (by omega : (qs a).length ≤ Q)
    exact add_le_add (ENNReal.div_le_div_right hl1 _) (mul_le_mul_left hl2 _)
  refine le_trans (expectedValue_mono _ hinner) ?_
  rw [expectedValue_add, expectedValue_mul_left_const]
  have hconst_le : expectedValue (sampleTape n) (fun _ => ((Q - 1 : Nat) : ENNReal) / 2 ^ 127) ≤
      ((Q - 1 : Nat) : ENNReal) / 2 ^ 127 :=
    expectedValue_le_of_le _ fun _ => le_rfl
  calc expectedValue (sampleTape n) (fun _ => ((Q - 1 : Nat) : ENNReal) / 2 ^ 127) +
        (Q : ENNReal) * expectedValue (sampleTape n) surplus
      ≤ ((Q - 1 : Nat) : ENNReal) / 2 ^ 127 + (Q : ENNReal) * (1 / (2 : ENNReal) ^ 256) :=
        add_le_add hconst_le (mul_le_mul_right (expected_surplus_le hn) _)
    _ ≤ ((Q - 1 : Nat) : ENNReal) / 2 ^ 127 + 1 / (2 : ENNReal) ^ 127 := by
        gcongr
        have hQc : (Q : ENNReal) ≤ (2 : ENNReal) ^ 127 := by
          have h := Nat.cast_le (α := ENNReal).mpr hQmax
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
        calc (Q : ENNReal) * (1 / (2 : ENNReal) ^ 256)
            ≤ (2 : ENNReal) ^ 127 * (1 / (2 : ENNReal) ^ 256) := mul_le_mul_left hQc _
          _ ≤ (2 : ENNReal) ^ 127 * (1 / (2 : ENNReal) ^ 254) := by
              gcongr <;> norm_num
          _ = 1 / (2 : ENNReal) ^ 127 := by
              have h254 : (2 : ENNReal) ^ 254 = 2 ^ 127 * 2 ^ 127 := by rw [← pow_add]
              rw [h254, one_div, one_div,
                ENNReal.mul_inv (Or.inl (pow_ne_zero 127 (by norm_num))) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
                ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero 127 (by norm_num)) (ENNReal.pow_ne_top (by norm_num)),
                one_mul]
    _ = (Q : ENNReal) / 2 ^ 127 := by
        rw [← ENNReal.add_div]
        congr 1
        have : (Q - 1 : Nat) + 1 = Q := by omega
        exact_mod_cast this

end ShrincsGolfCandidate.SecurityOccupancy
