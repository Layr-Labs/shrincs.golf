import ShrincsGolfCandidate.W2.Sec.Occupancy

/-!
# Wave 2 FORS (`6` trees of height `14`, `2` trees of height `13`) + PoW (`150 / 2^24`) Coverage Rate

The digest still carries eight 14-bit slices. Trees `0..5` open leaf `slice`, trees `6, 7`
open leaf `slice / 2` (`leafKey`). Proves that for any fixed signing tape
`t : List (Pos × ForsIdx)` and any bijective bit-field extraction
`BitVec 256 ≃ BitVec 24 × Pos × ForsIdx × BitVec 76`, the probability that a fresh uniform
256-bit `H_msg` output passes PoW (`< 150`) and has all 8 opened FORS leaves covered by `t`
is at most `Occupancy.density (t.map Prod.fst)`: at a position visited `v` times at most
`v` leaves per tree are revealed, i.e. at most `v` slices in a tall tree and `2 v` slices in a
short tree, hence at most `4 v^8` slice vectors.
-/

namespace ShrincsGolfCandidate.W2.Sec.FtsCoverage

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W2.Sec.Occupancy
open scoped ENNReal
set_option linter.constructorNameAsVariable false

/-- Eight 14-bit FORS tree leaf indices. -/
abbrev ForsIdx := Fin 8 → BitVec 14

/-- One honest signing's `(position, FORS indices)` record on the pre-sampled tape. -/
abbrev DigestRow := Pos × ForsIdx

/-- Full signing digest tape. -/
abbrev DigestTape := List DigestRow

/-- PoW predicate: 24-bit field `< 150` (acceptance probability `150 / 2^24`). -/
def powOk (x : BitVec 24) : Bool := decide (x.toNat < 150)

/-- Number of low slice bits ignored by tree `j`: `0` for the six height-14 trees, `1` for the
two height-13 trees (`j = 6, 7`). -/
def leafShift (j : Fin 8) : Nat := if j.val < 6 then 0 else 1

/-- Leaf of tree `j` opened by the 14-bit digest slice `i`. -/
def leafKey (j : Fin 8) (i : BitVec 14) : Nat := i.toNat / 2 ^ leafShift j

theorem leafKey_of_lt {j : Fin 8} (hj : j.val < 6) (i : BitVec 14) : leafKey j i = i.toNat := by
  simp [leafKey, leafShift, hj]

theorem leafKey_of_ge {j : Fin 8} (hj : ¬ j.val < 6) (i : BitVec 14) :
    leafKey j i = i.toNat / 2 := by
  simp [leafKey, leafShift, hj]

/-- All 14-bit slices opening the same leaf of tree `j` as the slice `x`. -/
def leafFiber (j : Fin 8) (x : BitVec 14) : Finset (BitVec 14) :=
  Finset.univ.filter fun i => leafKey j i = leafKey j x

theorem mem_leafFiber {j : Fin 8} {x i : BitVec 14} :
    i ∈ leafFiber j x ↔ leafKey j i = leafKey j x := by
  unfold leafFiber
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem card_leafFiber_le (j : Fin 8) (x : BitVec 14) :
    (leafFiber j x).card ≤ 2 ^ leafShift j := by
  have hK : 0 < 2 ^ leafShift j := by positivity
  have h : (leafFiber j x).card ≤ (Finset.range (2 ^ leafShift j)).card := by
    refine Finset.card_le_card_of_injOn (fun i => i.toNat % 2 ^ leafShift j) ?_ ?_
    · intro i _
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.mod_lt _ hK
    · intro a ha b hb hab
      have ha' : leafKey j a = leafKey j x := mem_leafFiber.mp (Finset.mem_coe.mp ha)
      have hb' : leafKey j b = leafKey j x := mem_leafFiber.mp (Finset.mem_coe.mp hb)
      have hdiv : a.toNat / 2 ^ leafShift j = b.toNat / 2 ^ leafShift j := ha'.trans hb'.symm
      have hmod : a.toNat % 2 ^ leafShift j = b.toNat % 2 ^ leafShift j := hab
      apply BitVec.eq_of_toNat_eq
      calc a.toNat = 2 ^ leafShift j * (a.toNat / 2 ^ leafShift j) + a.toNat % 2 ^ leafShift j :=
            (Nat.div_add_mod _ _).symm
        _ = 2 ^ leafShift j * (b.toNat / 2 ^ leafShift j) + b.toNat % 2 ^ leafShift j := by
            rw [hdiv, hmod]
        _ = b.toNat := Nat.div_add_mod _ _
  simpa using h

/-- Sample `n` i.i.d. uniform `(Pos × ForsIdx)` rows. -/
def sampleDigestTape : Nat → ProbComp DigestTape
  | 0 => pure []
  | n + 1 => do
      let r ← ($ᵗ DigestRow : ProbComp DigestRow)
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

/-- Projecting a digest tape to positions yields the exact `Occupancy.sampleTape` distribution. -/
theorem sampleDigestTape_map_fst (n : Nat) :
    𝒮[(List.map Prod.fst) <$> sampleDigestTape n] = 𝒮[sampleTape n] := by
  induction n with
  | zero => simp [sampleDigestTape, sampleTape]
  | succ n ih =>
      simp only [sampleDigestTape, sampleTape, map_bind, map_pure, List.map_cons, evalSPMF_bind]
      have hfst : 𝒮[Prod.fst <$> ($ᵗ DigestRow : ProbComp DigestRow)] = 𝒮[($ᵗ Pos : ProbComp Pos)] :=
        evalSPMF_map_fst_uniformSample_prod
      have h1 : 𝒮[($ᵗ DigestRow : ProbComp DigestRow) >>= fun r =>
            sampleDigestTape n >>= fun rest => pure (r.1 :: rest.map Prod.fst)] =
          𝒮[($ᵗ DigestRow : ProbComp DigestRow) >>= fun r =>
            ((List.map Prod.fst) <$> sampleDigestTape n) >>= fun ps => pure (r.1 :: ps)] := by
        simp only [bind_map_left]
      have h2 : 𝒮[($ᵗ DigestRow : ProbComp DigestRow) >>= fun r =>
            ((List.map Prod.fst) <$> sampleDigestTape n) >>= fun ps => pure (r.1 :: ps)] =
          𝒮[(Prod.fst <$> ($ᵗ DigestRow : ProbComp DigestRow)) >>= fun p =>
            sampleTape n >>= fun ps => pure (p :: ps)] := by
        simp only [evalSPMF_bind, evalSPMF_map, ih]
        simp [bind_map_left]
      have h3 : 𝒮[(Prod.fst <$> ($ᵗ DigestRow : ProbComp DigestRow)) >>= fun p =>
            sampleTape n >>= fun ps => pure (p :: ps)] =
          𝒮[($ᵗ Pos : ProbComp Pos) >>= fun p => sampleTape n >>= fun ps => pure (p :: ps)] := by
        rw [evalSPMF_bind, hfst, ← evalSPMF_bind]
      simpa only [evalSPMF_bind] using h1.trans (h2.trans h3)

/-- All 8 opened FORS leaves at position `pos` were opened by some row of `t` at `pos`. -/
def covered (t : DigestTape) (pos : Pos) (idx : ForsIdx) : Prop :=
  ∀ j : Fin 8, ∃ row ∈ t, row.1 = pos ∧ leafKey j (row.2 j) = leafKey j (idx j)

theorem covered_mono {t₁ t₂ : DigestTape} (hsub : ∀ r ∈ t₁, r ∈ t₂) {pos : Pos} {idx : ForsIdx}
    (hc : covered t₁ pos idx) : covered t₂ pos idx := by
  intro j
  obtain ⟨r, hr, hp, hi⟩ := hc j
  exact ⟨r, hsub r hr, hp, hi⟩

/-- The finite set of digest slices that open an already revealed leaf of tree `j` at position
`pos` on tape `t`. -/
def revealedLeaves (t : DigestTape) (pos : Pos) (j : Fin 8) : Finset (BitVec 14) :=
  ((t.filter (fun r => decide (r.1 = pos))).map (fun r => r.2 j)).toFinset.biUnion (leafFiber j)

theorem covered_iff_mem_revealed (t : DigestTape) (pos : Pos) (idx : ForsIdx) :
    covered t pos idx ↔ ∀ j : Fin 8, idx j ∈ revealedLeaves t pos j := by
  constructor
  · intro h j
    obtain ⟨r, hr, hp, hi⟩ := h j
    simp only [revealedLeaves, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
      List.mem_filter, decide_eq_true_eq, mem_leafFiber]
    exact ⟨r.2 j, ⟨r, ⟨hr, hp⟩, rfl⟩, hi.symm⟩
  · intro h j
    have hj := h j
    simp only [revealedLeaves, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
      List.mem_filter, decide_eq_true_eq, mem_leafFiber] at hj
    obtain ⟨x, ⟨r, ⟨hr, hp⟩, rfl⟩, hi⟩ := hj
    exact ⟨r, hr, hp, hi.symm⟩

private theorem filter_length_eq_visits (t : DigestTape) (pos : Pos) :
    (t.filter (fun r => decide (r.1 = pos))).length = visits (t.map Prod.fst) pos := by
  unfold visits
  induction t with
  | nil => simp
  | cons r rs ih =>
      by_cases hp : r.1 = pos
      · simp [hp, ih, Nat.add_comm]
      · simp [hp, ih]

theorem card_revealedLeaves_le_visits (t : DigestTape) (pos : Pos) (j : Fin 8) :
    (revealedLeaves t pos j).card ≤ visits (t.map Prod.fst) pos * 2 ^ leafShift j := by
  unfold revealedLeaves
  refine (Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => card_leafFiber_le j x)).trans ?_
  refine Nat.mul_le_mul_right _ ?_
  have h1 : ((t.filter (fun r => decide (r.1 = pos))).map (fun r => r.2 j)).toFinset.card ≤
      ((t.filter (fun r => decide (r.1 = pos))).map (fun r => r.2 j)).length :=
    List.toFinset_card_le _
  rw [List.length_map] at h1
  exact h1.trans_eq (filter_length_eq_visits t pos)

private theorem card_powOk :
    (Finset.univ.filter (fun x : BitVec 24 => powOk x = true)).card = 150 := by
  have hbij : Finset.univ.filter (fun x : BitVec 24 => powOk x = true) =
      (Finset.range 150).image (fun n => BitVec.ofNat 24 n) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, powOk, decide_eq_true_eq,
      Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      refine ⟨x.toNat, hx, ?_⟩
      exact BitVec.eq_of_toNat_eq (by simp)
    · rintro ⟨n, hn, rfl⟩
      rw [BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by omega : n < 2 ^ 24)).symm ▸ hn
  rw [hbij, Finset.card_image_of_injOn]
  · exact Finset.card_range 150
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have h := congrArg BitVec.toNat hab
    simp only [BitVec.toNat_ofNat] at h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h

theorem prob_powOk :
    Pr[fun x : BitVec 24 => powOk x = true | ($ᵗ BitVec 24 : ProbComp (BitVec 24))] =
      (150 : ENNReal) / (2 : ENNReal) ^ 24 := by
  rw [probEvent_eq_tsum_ite, tsum_fintype]
  have hterm : ∀ x : BitVec 24,
      (if powOk x = true then Pr[= x | ($ᵗ BitVec 24 : ProbComp (BitVec 24))] else 0) =
      if powOk x = true then ((2 : ENNReal) ^ 24)⁻¹ else 0 := by
    intro x
    split
    · rw [probOutput_uniformSample]; norm_num
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    card_powOk, div_eq_mul_inv]
  simp

private theorem prod_leafShift : ∏ j : Fin 8, 2 ^ leafShift j = 4 := by
  rw [Fin.prod_univ_eight]; decide

/-- Cardinality bound on FORS-covered slice vectors at a fixed position `pos`. -/
theorem card_covered_at_pos (t : DigestTape) (pos : Pos) :
    (Fintype.piFinset (fun j : Fin 8 => revealedLeaves t pos j)).card ≤
      4 * (visits (t.map Prod.fst) pos) ^ 8 := by
  rw [Fintype.card_piFinset]
  calc ∏ j : Fin 8, (revealedLeaves t pos j).card
      ≤ ∏ j : Fin 8, (visits (t.map Prod.fst) pos * 2 ^ leafShift j) :=
          Finset.prod_le_prod' fun j _ => card_revealedLeaves_le_visits t pos j
    _ = 4 * (visits (t.map Prod.fst) pos) ^ 8 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            prod_leafShift, Nat.mul_comm]

private theorem card_bitvec_eq (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by
  simp

/-- **Wave 2 FORS + PoW coverage rate per fresh `H_msg` query.**
Parametric over any bijective field extraction from `BitVec 256`. -/
theorem fors_coverage_rate_le
    (split : BitVec 256 ≃ BitVec 24 × Pos × ForsIdx × BitVec 76)
    (t : DigestTape) :
    Pr[fun y : BitVec 256 =>
        powOk (split y).1 = true ∧ covered t (split y).2.1 (split y).2.2.1 |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      Occupancy.density (t.map Prod.fst) := by
  classical
  let α := BitVec 24 × Pos × ForsIdx × BitVec 76
  let P : α → Prop := fun z => powOk z.1 = true ∧ covered t z.2.1 z.2.2.1
  have hmap : Pr[fun y : BitVec 256 => P (split y) | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      Pr[P | ($ᵗ α : ProbComp α)] := by
    change Pr[P ∘ split | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = _
    rw [← probEvent_map ($ᵗ BitVec 256) split P]
    rw [probEvent_def, evalSPMF_map_bijective_uniform_cross (α := BitVec 256) split split.bijective, ← probEvent_def]
  change Pr[fun y : BitVec 256 => P (split y) | _] ≤ _
  rw [hmap, probEvent_eq_tsum_ite, tsum_fintype]
  have hcard_α : Fintype.card α = 2 ^ 256 := by
    change Fintype.card (BitVec 24 × BitVec 44 × (Fin 8 → BitVec 14) × BitVec 76) = 2 ^ 256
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
  let goodPow : Finset (BitVec 24) := Finset.univ.filter (fun x => powOk x = true)
  let goodPairs : Finset (Pos × ForsIdx) :=
    (Finset.univ : Finset Pos).biUnion fun pos =>
      (Fintype.piFinset (fun j : Fin 8 => revealedLeaves t pos j)).image (fun idx => (pos, idx))
  let box : Finset (BitVec 24 × (Pos × ForsIdx) × BitVec 76) :=
    goodPow ×ˢ (goodPairs ×ˢ (Finset.univ : Finset (BitVec 76)))
  let embed : α → BitVec 24 × (Pos × ForsIdx) × BitVec 76 :=
    fun ⟨b, p, idx, r⟩ => (b, (p, idx), r)
  have hcard_le : (Finset.univ.filter P).card ≤ box.card := by
    refine Finset.card_le_card_of_injOn embed ?_ ?_
    · intro ⟨b, p, idx, r⟩ hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P] at hz
      simp only [Finset.mem_coe, box, embed, Finset.mem_product, Finset.mem_univ, and_true]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hz.1⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_univ p, Finset.mem_image.mpr ⟨idx, ?_, rfl⟩⟩
      rw [Fintype.mem_piFinset]
      exact (covered_iff_mem_revealed t p idx).mp hz.2
    · intro ⟨b₁, p₁, idx₁, r₁⟩ _ ⟨b₂, p₂, idx₂, r₂⟩ _ heq
      simp only [embed, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      rfl
  have hcard_pairs : goodPairs.card ≤ 4 * sumPow8 (t.map Prod.fst) := by
    calc goodPairs.card
        ≤ ∑ pos ∈ (Finset.univ : Finset Pos),
            ((Fintype.piFinset (fun j : Fin 8 => revealedLeaves t pos j)).image (fun idx => (pos, idx))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ pos ∈ (Finset.univ : Finset Pos),
            (Fintype.piFinset (fun j : Fin 8 => revealedLeaves t pos j)).card :=
            Finset.sum_le_sum fun pos _ => Finset.card_image_le
      _ ≤ ∑ pos ∈ (Finset.univ : Finset Pos), 4 * (visits (t.map Prod.fst) pos) ^ 8 :=
            Finset.sum_le_sum fun pos _ => card_covered_at_pos t pos
      _ = 4 * sumPow8 (t.map Prod.fst) := by rw [← Finset.mul_sum]; rfl
  have hcard_P : (Finset.univ.filter P).card ≤ 150 * sumPow8 (t.map Prod.fst) * 2 ^ 78 := by
    calc (Finset.univ.filter P).card
        ≤ box.card := hcard_le
      _ = goodPow.card * (goodPairs.card * (Finset.univ : Finset (BitVec 76)).card) := by
            simp only [box, Finset.card_product]
      _ = 150 * (goodPairs.card * 2 ^ 76) := by
            rw [card_powOk, Finset.card_univ, card_bitvec_eq]
      _ ≤ 150 * ((4 * sumPow8 (t.map Prod.fst)) * 2 ^ 76) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard_pairs)
      _ = 150 * sumPow8 (t.map Prod.fst) * 2 ^ 78 := by ring
  have hcast : ((Finset.univ.filter P).card : ENNReal) ≤
      (150 : ENNReal) * (sumPow8 (t.map Prod.fst) : ENNReal) * (2 : ENNReal) ^ 78 := by
    have h := Nat.cast_le (α := ENNReal).mpr hcard_P
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  calc ((Finset.univ.filter P).card : ENNReal) * ((2 : ENNReal) ^ 256)⁻¹
      ≤ ((150 : ENNReal) * (sumPow8 (t.map Prod.fst) : ENNReal) * (2 : ENNReal) ^ 78) *
          ((2 : ENNReal) ^ 256)⁻¹ := mul_le_mul' hcast le_rfl
    _ = (sumPow8 (t.map Prod.fst) : ENNReal) * (150 : ENNReal) *
          (((2 : ENNReal) ^ 78 * ((2 : ENNReal) ^ 78)⁻¹) * ((2 : ENNReal) ^ 178)⁻¹) := by
          rw [show (256 : Nat) = 78 + 178 by rfl, pow_add,
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
          ring
    _ = (sumPow8 (t.map Prod.fst) : ENNReal) * (150 : ENNReal) / (2 : ENNReal) ^ 178 := by
          rw [ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul, div_eq_mul_inv]

end ShrincsGolfCandidate.W2.Sec.FtsCoverage

#print axioms ShrincsGolfCandidate.W2.Sec.FtsCoverage.sampleDigestTape_map_fst
#print axioms ShrincsGolfCandidate.W2.Sec.FtsCoverage.fors_coverage_rate_le
