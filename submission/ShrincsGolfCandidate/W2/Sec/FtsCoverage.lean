import ShrincsGolfCandidate.W2.Sec.Occupancy
import ShrincsGolfCandidate.W2.Spec.Fors

/-!
# Wave 3 PORS+FP `(k = 9, a = 17, m_max = 94)` + PoW (`78 / 2^8`) Coverage Rate

Proves that for any fixed signing tape `t : List (Pos × ForsIdx)` and any
bijective bit-field extraction `BitVec 256 ≃ BitVec 8 × Pos × ForsIdx × BitVec 51`,
the probability that a fresh uniform 256-bit `H_msg` output passes PoW (`< 78`)
and has all 9 distinct PORS leaf indices covered by `t` is at most
`Occupancy.density (t.map Prod.fst)`.

Also defines the conditional tape distribution `sampleDigestRow` / `sampleDigestTape`
drawing `pos ← $ᵗ Pos` independently of `idx ← sampleGoodIdx` (uniform over
`{idx : ForsIdx | porsIdxGood idx = true}`), whose first-coordinate projection is
still identically `Occupancy.sampleTape`.
-/

namespace ShrincsGolfCandidate.W2.Sec.FtsCoverage

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W2.Sec.Occupancy
open ShrincsGolfCandidate.W2.Spec
open scoped ENNReal
set_option linter.constructorNameAsVariable false

/-- Nine 17-bit PORS+FP leaf indices (single tree of `2^17` leaves). -/
abbrev ForsIdx := Fin 9 → BitVec 17

/-- One honest signing's `(position, PORS indices)` record on the pre-sampled tape. -/
abbrev DigestRow := Pos × ForsIdx

/-- Full signing digest tape. -/
abbrev DigestTape := List DigestRow

/-- PoW predicate: 8-bit field `< 78` (acceptance probability `78 / 256`). -/
def powOk (x : BitVec 8) : Bool := decide (x.toNat < 78)

/-- Subtype of PORS-valid 9-tuples (`porsIdxGood idx = true`). -/
abbrev GoodForsIdx := { idx : ForsIdx // porsIdxGood idx = true }

private def sampleGoodIdxWitness : ForsIdx := fun i => BitVec.ofNat 17 i.val

private theorem sampleGoodIdxWitness_good : porsIdxGood sampleGoodIdxWitness = true := by
  decide

theorem goodForsIdx_nonempty : Nonempty GoodForsIdx :=
  ⟨⟨sampleGoodIdxWitness, sampleGoodIdxWitness_good⟩⟩

instance : NeZero (Fintype.card GoodForsIdx) :=
  ⟨Nat.ne_of_gt (Fintype.card_pos_iff.mpr goodForsIdx_nonempty)⟩

/-- Uniform distribution on PORS-valid index tuples `{idx : ForsIdx | porsIdxGood idx = true}`. -/
noncomputable def sampleGoodIdx : ProbComp ForsIdx :=
  (fun i : Fin (Fintype.card GoodForsIdx) => ((Fintype.equivFin GoodForsIdx).symm i).val) <$>
    ($ᵗ Fin (Fintype.card GoodForsIdx) : ProbComp (Fin (Fintype.card GoodForsIdx)))

theorem probOutput_sampleGoodIdx (idx : ForsIdx) :
    Pr[= idx | sampleGoodIdx] =
      if porsIdxGood idx = true then (Fintype.card GoodForsIdx : ENNReal)⁻¹ else 0 := by
  unfold sampleGoodIdx
  let f : Fin (Fintype.card GoodForsIdx) → ForsIdx :=
    fun i => ((Fintype.equivFin GoodForsIdx).symm i).val
  have hfinj : Function.Injective f := by
    intro a b hab
    exact (Fintype.equivFin GoodForsIdx).symm.injective (Subtype.ext hab)
  by_cases hg : porsIdxGood idx = true
  · simp only [hg, ↓reduceIte]
    let i₀ : Fin (Fintype.card GoodForsIdx) := Fintype.equivFin GoodForsIdx ⟨idx, hg⟩
    have hfi : f i₀ = idx := by simp [f, i₀]
    rw [← hfi, probOutput_map_injective ($ᵗ Fin (Fintype.card GoodForsIdx)) hfinj i₀,
      probOutput_uniformSample, Fintype.card_fin]
  · rw [if_neg hg]
    rw [probOutput_map_eq_tsum]
    have hzero : ∀ i : Fin (Fintype.card GoodForsIdx),
        Pr[= i | ($ᵗ Fin (Fintype.card GoodForsIdx))] *
          Pr[= idx | (pure ((Fintype.equivFin GoodForsIdx).symm i).val : ProbComp ForsIdx)] = 0 := by
      intro i
      rw [probOutput_pure]
      have hne : idx ≠ ((Fintype.equivFin GoodForsIdx).symm i).val := fun h =>
        hg (h ▸ ((Fintype.equivFin GoodForsIdx).symm i).property)
      rw [if_neg hne, mul_zero]
    exact (tsum_congr hzero).trans tsum_zero

/-- Sample one `(Pos, ForsIdx)` tape row: uniform `Pos` independent of uniform `GoodForsIdx`. -/
noncomputable def sampleDigestRow : ProbComp DigestRow := do
  let pos ← ($ᵗ Pos : ProbComp Pos)
  let idx ← sampleGoodIdx
  pure (pos, idx)

theorem probOutput_sampleDigestRow (row : DigestRow) :
    Pr[= row | sampleDigestRow] =
      if porsIdxGood row.2 = true then
        ((2 : ENNReal) ^ 44)⁻¹ * (Fintype.card GoodForsIdx : ENNReal)⁻¹
      else 0 := by
  unfold sampleDigestRow
  simp only [probOutput_bind_eq_tsum, probOutput_pure]
  have hinner : ∀ pos' : Pos,
      (∑' idx' : ForsIdx, Pr[= idx' | sampleGoodIdx] *
        (if row = (pos', idx') then (1 : ENNReal) else 0)) =
      if row.1 = pos' then Pr[= row.2 | sampleGoodIdx] else 0 := by
    intro pos'
    by_cases hp : row.1 = pos'
    · rcases row with ⟨p, idx⟩
      dsimp only at hp ⊢
      subst hp
      rw [tsum_eq_single idx]
      · simp
      · intro idx' hne; simp [Ne.symm hne]
    · have h0 : ∀ idx' : ForsIdx,
          Pr[= idx' | sampleGoodIdx] * (if row = (pos', idx') then (1 : ENNReal) else 0) = 0 := by
        intro idx'
        have hne : row ≠ (pos', idx') := fun h => hp (congrArg Prod.fst h)
        simp [hne]
      simp only [h0, tsum_zero, hp, ↓reduceIte]
  simp_rw [hinner]
  rw [tsum_eq_single row.1]
  · simp only [↓reduceIte, probOutput_uniformSample, probOutput_sampleGoodIdx]
    have hcard : Fintype.card Pos = 2 ^ 44 := by simp
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
    split
    · rfl
    · exact mul_zero _
  · intro pos' hne; simp [Ne.symm hne]

instance : NeverFail sampleGoodIdx := by
  unfold sampleGoodIdx
  infer_instance

theorem evalSPMF_map_fst_sampleDigestRow :
    𝒮[Prod.fst <$> sampleDigestRow] = 𝒮[($ᵗ Pos : ProbComp Pos)] := by
  unfold sampleDigestRow
  simp only [map_bind, map_pure]
  rw [evalSPMF_ext_iff]
  intro p'
  rw [probOutput_bind_eq_tsum]
  have hinner : ∀ pos : Pos,
      Pr[= p' | sampleGoodIdx >>= fun _ => pure pos] = Pr[= p' | (pure pos : ProbComp Pos)] := by
    intro pos
    rw [probOutput_bind_const]
    simp
  simp_rw [hinner, probOutput_pure]
  rw [tsum_eq_single p']
  · simp
  · intro pos' hne; simp [Ne.symm hne]

/-- Sample `n` i.i.d. `(Pos, GoodForsIdx)` rows. -/
noncomputable def sampleDigestTape : Nat → ProbComp DigestTape
  | 0 => pure []
  | n + 1 => do
      let r ← sampleDigestRow
      let rest ← sampleDigestTape n
      pure (r :: rest)

theorem sampleDigestTape_length {n : Nat} {t : DigestTape} (ht : t ∈ support (sampleDigestTape n)) :
    t.length = n := by
  induction n generalizing t with
  | zero => simpa [sampleDigestTape] using ht
  | succ n ih =>
      rw [sampleDigestTape, mem_support_bind_iff] at ht
      obtain ⟨r, _, ht⟩ := ht
      rw [mem_support_bind_iff] at ht
      obtain ⟨rest, hr, ht⟩ := ht
      simp only [mem_support_pure_iff] at ht
      subst t
      simp [ih hr]

theorem mem_support_sampleDigestRow_good {row : DigestRow} (h : row ∈ support sampleDigestRow) :
    porsIdxGood row.2 = true := by
  by_contra hng
  have h0 : Pr[= row | sampleDigestRow] = 0 := by rw [probOutput_sampleDigestRow, if_neg hng]
  exact ((probOutput_eq_zero_iff sampleDigestRow row).mp h0) h

theorem mem_support_sampleDigestTape_good {n : Nat} {t : DigestTape}
    (ht : t ∈ support (sampleDigestTape n)) : ∀ row ∈ t, porsIdxGood row.2 = true := by
  induction n generalizing t with
  | zero =>
      simp only [sampleDigestTape, support_pure, Set.mem_singleton_iff] at ht
      subst ht; intro _ h; cases h
  | succ n ih =>
      rw [sampleDigestTape, mem_support_bind_iff] at ht
      obtain ⟨r, hr, ht⟩ := ht
      rw [mem_support_bind_iff] at ht
      obtain ⟨rest, hrest, ht⟩ := ht
      simp only [mem_support_pure_iff] at ht
      subst t
      intro row hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact mem_support_sampleDigestRow_good hr
      · exact ih hrest row hmem'

/-- Projecting a digest tape to positions yields the exact `Occupancy.sampleTape` distribution. -/
theorem sampleDigestTape_map_fst (n : Nat) :
    𝒮[(List.map Prod.fst) <$> sampleDigestTape n] = 𝒮[sampleTape n] := by
  induction n with
  | zero => simp [sampleDigestTape, sampleTape]
  | succ n ih =>
      simp only [sampleDigestTape, sampleTape, map_bind, map_pure, List.map_cons, evalSPMF_bind]
      have hfst : 𝒮[Prod.fst <$> sampleDigestRow] = 𝒮[($ᵗ Pos : ProbComp Pos)] :=
        evalSPMF_map_fst_sampleDigestRow
      have h1 : 𝒮[sampleDigestRow >>= fun r =>
            sampleDigestTape n >>= fun rest => pure (r.1 :: rest.map Prod.fst)] =
          𝒮[sampleDigestRow >>= fun r =>
            ((List.map Prod.fst) <$> sampleDigestTape n) >>= fun ps => pure (r.1 :: ps)] := by
        simp only [bind_map_left]
      have h2 : 𝒮[sampleDigestRow >>= fun r =>
            ((List.map Prod.fst) <$> sampleDigestTape n) >>= fun ps => pure (r.1 :: ps)] =
          𝒮[(Prod.fst <$> sampleDigestRow) >>= fun p =>
            sampleTape n >>= fun ps => pure (p :: ps)] := by
        simp only [evalSPMF_bind, evalSPMF_map, ih]
        simp [bind_map_left]
      have h3 : 𝒮[(Prod.fst <$> sampleDigestRow) >>= fun p =>
            sampleTape n >>= fun ps => pure (p :: ps)] =
          𝒮[($ᵗ Pos : ProbComp Pos) >>= fun p => sampleTape n >>= fun ps => pure (p :: ps)] := by
        rw [evalSPMF_bind, hfst, ← evalSPMF_bind]
      simpa only [evalSPMF_bind] using h1.trans (h2.trans h3)

/-- All 9 distinct PORS leaf indices at position `pos` appeared in some row of `t` at `pos`. -/
def covered (t : DigestTape) (pos : Pos) (idx : ForsIdx) : Prop :=
  Function.Injective idx ∧ ∀ j : Fin 9, ∃ row ∈ t, row.1 = pos ∧ ∃ i : Fin 9, row.2 i = idx j

theorem covered_mono {t₁ t₂ : DigestTape} (hsub : ∀ r ∈ t₁, r ∈ t₂) {pos : Pos} {idx : ForsIdx}
    (hc : covered t₁ pos idx) : covered t₂ pos idx := by
  refine ⟨hc.1, fun j => ?_⟩
  obtain ⟨r, hr, hp, i, hi⟩ := hc.2 j
  exact ⟨r, hsub r hr, hp, i, hi⟩

/-- The finite set of revealed leaves in the single PORS tree at position `pos` on tape `t`. -/
def revealedLeaves (t : DigestTape) (pos : Pos) : Finset (BitVec 17) :=
  ((t.filter (fun r => decide (r.1 = pos))).flatMap (fun r => List.ofFn r.2)).toFinset

theorem covered_iff_mem_revealed (t : DigestTape) (pos : Pos) (idx : ForsIdx) :
    covered t pos idx ↔ Function.Injective idx ∧ ∀ j : Fin 9, idx j ∈ revealedLeaves t pos := by
  constructor
  · rintro ⟨hinj, h⟩
    refine ⟨hinj, fun j => ?_⟩
    obtain ⟨r, hr, hp, i, hi⟩ := h j
    simp only [revealedLeaves, List.mem_toFinset, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq, List.mem_ofFn]
    exact ⟨r, ⟨hr, hp⟩, i, hi⟩
  · rintro ⟨hinj, h⟩
    refine ⟨hinj, fun j => ?_⟩
    have hj := h j
    simp only [revealedLeaves, List.mem_toFinset, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq, List.mem_ofFn] at hj
    obtain ⟨r, ⟨hr, hp⟩, i, hi⟩ := hj
    exact ⟨r, hr, hp, i, hi⟩

private theorem filter_length_eq_visits (t : DigestTape) (pos : Pos) :
    (t.filter (fun r => decide (r.1 = pos))).length = visits (t.map Prod.fst) pos := by
  unfold visits
  induction t with
  | nil => simp
  | cons r rs ih =>
      by_cases hp : r.1 = pos
      · simp [hp, ih, Nat.add_comm]
      · simp [hp, ih]

private theorem flatMap_ofFn_length {α β : Type} {k : Nat} (l : List α) (f : α → Fin k → β) :
    (l.flatMap fun r => List.ofFn (f r)).length = k * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_ofFn, ih, List.length_cons]
      ring

theorem card_revealedLeaves_le_visits (t : DigestTape) (pos : Pos) :
    (revealedLeaves t pos).card ≤ 9 * visits (t.map Prod.fst) pos := by
  have h1 : (revealedLeaves t pos).card ≤
      ((t.filter (fun r => decide (r.1 = pos))).flatMap (fun r => List.ofFn r.2)).length :=
    List.toFinset_card_le _
  rw [flatMap_ofFn_length, filter_length_eq_visits] at h1
  exact h1

private theorem card_powOk :
    (Finset.univ.filter (fun x : BitVec 8 => powOk x = true)).card = 78 := by
  have hbij : Finset.univ.filter (fun x : BitVec 8 => powOk x = true) =
      (Finset.range 78).image (fun n => BitVec.ofNat 8 n) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, powOk, decide_eq_true_eq,
      Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      refine ⟨x.toNat, hx, ?_⟩
      exact BitVec.eq_of_toNat_eq (by simp)
    · rintro ⟨n, hn, rfl⟩
      rw [BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by omega : n < 2 ^ 8)).symm ▸ hn
  rw [hbij, Finset.card_image_of_injOn]
  · exact Finset.card_range 78
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have h := congrArg BitVec.toNat hab
    simp only [BitVec.toNat_ofNat] at h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h

theorem prob_powOk :
    Pr[fun x : BitVec 8 => powOk x = true | ($ᵗ BitVec 8 : ProbComp (BitVec 8))] =
      (78 : ENNReal) / (2 : ENNReal) ^ 8 := by
  rw [probEvent_eq_tsum_ite, tsum_fintype]
  have hterm : ∀ x : BitVec 8,
      (if powOk x = true then Pr[= x | ($ᵗ BitVec 8 : ProbComp (BitVec 8))] else 0) =
      if powOk x = true then ((2 : ENNReal) ^ 8)⁻¹ else 0 := by
    intro x
    split
    · rw [probOutput_uniformSample]; norm_num
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    card_powOk, div_eq_mul_inv]
  simp

private def coveredIdxsAt (t : DigestTape) (pos : Pos) : Finset ForsIdx :=
  (Fintype.piFinset (fun _ : Fin 9 => revealedLeaves t pos)).filter Function.Injective

private theorem descFactorial_mono {a b : Nat} (h : a ≤ b) :
    ∀ k, a.descFactorial k ≤ b.descFactorial k
  | 0 => le_rfl
  | k + 1 => by
      simp only [Nat.descFactorial_succ]
      exact Nat.mul_le_mul (Nat.sub_le_sub_right h k) (descFactorial_mono h k)

/-- Cardinality bound on PORS-covered injective 9-tuples at a fixed position `pos`. -/
theorem card_covered_at_pos (t : DigestTape) (pos : Pos) :
    (coveredIdxsAt t pos).card ≤ weight (visits (t.map Prod.fst) pos) := by
  classical
  have hcard_eq : (coveredIdxsAt t pos).card = (revealedLeaves t pos).card.descFactorial 9 := by
    rw [← Fintype.card_coe]
    let e : (coveredIdxsAt t pos) ≃ (Fin 9 ↪ revealedLeaves t pos) := {
      toFun := fun ⟨f, hf⟩ =>
        have hmem : ∀ j : Fin 9, f j ∈ revealedLeaves t pos :=
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1)
        have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
        ⟨fun j => ⟨f j, hmem j⟩, fun a b hab => hinj (congrArg Subtype.val hab)⟩
      invFun := fun g =>
        ⟨fun j => (g j).val, Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun j => (g j).property,
           fun a b hab => g.injective (Subtype.ext hab)⟩⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext rfl
      right_inv := fun g => by ext j; rfl
    }
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  rw [hcard_eq]
  unfold weight
  exact descFactorial_mono (card_revealedLeaves_le_visits t pos) 9

private theorem card_bitvec_eq (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by
  simp

/-- **Wave 3 PORS+FP + PoW coverage rate per fresh `H_msg` query.**
Parametric over any bijective field extraction from `BitVec 256`. -/
theorem fors_coverage_rate_le
    (split : BitVec 256 ≃ BitVec 8 × Pos × ForsIdx × BitVec 51)
    (t : DigestTape) :
    Pr[fun y : BitVec 256 =>
        powOk (split y).1 = true ∧ covered t (split y).2.1 (split y).2.2.1 |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      Occupancy.density (t.map Prod.fst) := by
  classical
  let α := BitVec 8 × Pos × ForsIdx × BitVec 51
  let P : α → Prop := fun z => powOk z.1 = true ∧ covered t z.2.1 z.2.2.1
  have hmap : Pr[fun y : BitVec 256 => P (split y) | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      Pr[P | ($ᵗ α : ProbComp α)] := by
    change Pr[P ∘ split | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = _
    rw [← probEvent_map ($ᵗ BitVec 256) split P]
    rw [probEvent_def, evalSPMF_map_bijective_uniform_cross (α := BitVec 256) split split.bijective, ← probEvent_def]
  change Pr[fun y : BitVec 256 => P (split y) | _] ≤ _
  rw [hmap, probEvent_eq_tsum_ite, tsum_fintype]
  have hcard_α : Fintype.card α = 2 ^ 256 := by
    change Fintype.card (BitVec 8 × BitVec 44 × (Fin 9 → BitVec 17) × BitVec 51) = 2 ^ 256
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, card_bitvec_eq, card_bitvec_eq, card_bitvec_eq, card_bitvec_eq]
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  have hterm : ∀ z : α, (if P z then Pr[= z | ($ᵗ α : ProbComp α)] else 0) =
      if P z then ((2 : ENNReal) ^ 256)⁻¹ else 0 := by
    intro z
    split
    · rw [probOutput_uniformSample, hcard_α, Nat.cast_pow, Nat.cast_ofNat]
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  let goodPow : Finset (BitVec 8) := Finset.univ.filter (fun x => powOk x = true)
  let goodPairs : Finset (Pos × ForsIdx) :=
    (Finset.univ : Finset Pos).biUnion fun pos =>
      (coveredIdxsAt t pos).image (fun idx => (pos, idx))
  let box : Finset (BitVec 8 × (Pos × ForsIdx) × BitVec 51) :=
    goodPow ×ˢ (goodPairs ×ˢ (Finset.univ : Finset (BitVec 51)))
  let embed : α → BitVec 8 × (Pos × ForsIdx) × BitVec 51 :=
    fun ⟨b, p, idx, r⟩ => (b, (p, idx), r)
  have hcard_le : (Finset.univ.filter P).card ≤ box.card := by
    refine Finset.card_le_card_of_injOn embed ?_ ?_
    · intro ⟨b, p, idx, r⟩ hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P] at hz
      simp only [Finset.mem_coe, box, embed, Finset.mem_product, Finset.mem_univ, and_true]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hz.1⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_univ p, Finset.mem_image.mpr ⟨idx, ?_, rfl⟩⟩
      have hc := (covered_iff_mem_revealed t p idx).mp hz.2
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hc.2, hc.1⟩
    · intro ⟨b₁, p₁, idx₁, r₁⟩ _ ⟨b₂, p₂, idx₂, r₂⟩ _ heq
      simp only [embed, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      rfl
  have hcard_pairs : goodPairs.card ≤ sumWeight (t.map Prod.fst) := by
    calc goodPairs.card
        ≤ ∑ pos ∈ (Finset.univ : Finset Pos),
            ((coveredIdxsAt t pos).image (fun idx => (pos, idx))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ pos ∈ (Finset.univ : Finset Pos), (coveredIdxsAt t pos).card :=
            Finset.sum_le_sum fun pos _ => Finset.card_image_le
      _ ≤ ∑ pos ∈ (Finset.univ : Finset Pos), weight (visits (t.map Prod.fst) pos) :=
            Finset.sum_le_sum fun pos _ => card_covered_at_pos t pos
      _ = sumWeight (t.map Prod.fst) := rfl
  have hcard_P : (Finset.univ.filter P).card ≤ 78 * sumWeight (t.map Prod.fst) * 2 ^ 51 := by
    calc (Finset.univ.filter P).card
        ≤ box.card := hcard_le
      _ = goodPow.card * (goodPairs.card * (Finset.univ : Finset (BitVec 51)).card) := by
            simp only [box, Finset.card_product]
      _ = 78 * (goodPairs.card * 2 ^ 51) := by
            rw [card_powOk, Finset.card_univ, card_bitvec_eq]
      _ = 78 * goodPairs.card * 2 ^ 51 := by ring
      _ ≤ 78 * sumWeight (t.map Prod.fst) * 2 ^ 51 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard_pairs)
  have hcast : ((Finset.univ.filter P).card : ENNReal) ≤
      (78 : ENNReal) * (sumWeight (t.map Prod.fst) : ENNReal) * (2 : ENNReal) ^ 51 := by
    have h := Nat.cast_le (α := ENNReal).mpr hcard_P
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  calc ((Finset.univ.filter P).card : ENNReal) * ((2 : ENNReal) ^ 256)⁻¹
      ≤ ((78 : ENNReal) * (sumWeight (t.map Prod.fst) : ENNReal) * (2 : ENNReal) ^ 51) *
          ((2 : ENNReal) ^ 256)⁻¹ := mul_le_mul' hcast le_rfl
    _ = (sumWeight (t.map Prod.fst) : ENNReal) * (78 : ENNReal) *
          (((2 : ENNReal) ^ 51 * ((2 : ENNReal) ^ 51)⁻¹) * ((2 : ENNReal) ^ 205)⁻¹) := by
          rw [show (256 : Nat) = 51 + 205 by rfl, pow_add,
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
          ring
    _ = (sumWeight (t.map Prod.fst) : ENNReal) * (78 : ENNReal) / (2 : ENNReal) ^ 205 := by
          rw [ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul, div_eq_mul_inv]

end ShrincsGolfCandidate.W2.Sec.FtsCoverage

#print axioms ShrincsGolfCandidate.W2.Sec.FtsCoverage.sampleDigestTape_map_fst
#print axioms ShrincsGolfCandidate.W2.Sec.FtsCoverage.fors_coverage_rate_le
