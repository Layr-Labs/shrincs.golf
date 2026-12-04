import ShrincsGolfCandidate.Bgs4.WidthBookCount
import ShrincsGolfCandidate.Bgs4.Security.BlindGame

/-! Exact uniform reprogramming of the first retained WOTS word.
Adapted from competition entry #167 for the projection-dependent word filter. -/
namespace ShrincsGolfCandidate.Bgs4.WidthWotsPatch
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security.FiniteTable Security.Circuit Security.BlindGame
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

abbrev filteredValidWots (l : Nat) := { v : WotsDigits // WidthBook.valid l v }

noncomputable def filteredValidWotsEquiv (l : Nat) : filteredValidWots l ≃ Fin ((WidthBook.N l - 1) + 1) := by
  classical
  have hcard : Fintype.card (filteredValidWots l) = (WidthBook.N l - 1) + 1 := by
    rw [Fintype.card_subtype]
    have hpos : (WidthBook.N l - 1) + 1 = WidthBook.N l :=
      Nat.sub_add_cancel (by unfold WidthBook.N; split_ifs <;> decide)
    rw [hpos]
    convert WidthBook.card_valid l
  exact Fintype.equivFinOfCardEq hcard

noncomputable def filteredSampleValidWots (l : Nat) : ProbComp (filteredValidWots l) :=
  (filteredValidWotsEquiv l).symm <$> ($ᵗ Fin ((WidthBook.N l - 1) + 1) : ProbComp (Fin ((WidthBook.N l - 1) + 1)))

@[simp] theorem filteredProbFailure_sampleValidWots (l : Nat) : Pr[⊥ | filteredSampleValidWots l] = 0 := by
  simp [filteredSampleValidWots]

theorem filteredProbOutput_sampleValidWots (l : Nat) (v : filteredValidWots l) :
    Pr[= v | filteredSampleValidWots l] = (WidthBook.N l : ENNReal)⁻¹ := by
  unfold filteredSampleValidWots
  conv_lhs => rw [← (filteredValidWotsEquiv l).symm_apply_apply v]
  rw [probOutput_map_injective _ (filteredValidWotsEquiv l).symm.injective ((filteredValidWotsEquiv l) v)]
  simp only [probOutput_uniformSample, Fintype.card_fin]
  have hpos : (WidthBook.N l - 1) + 1 = WidthBook.N l :=
    Nat.sub_add_cancel (by unfold WidthBook.N; split_ifs <;> decide)
  rw [hpos]
def filteredReencodeWots (l : Nat) (y : BitVec 256) (v : filteredValidWots l) : BitVec 256 :=
  combinePrfAns (encodeWots l v.1) (y.extractLsb' 128 128)

/-- Variant of `WidthBook.decode l` returning `Option (filteredValidWots l)`. -/
def filteredDecodeValidWots (l : Nat) (y : BitVec 256) : Option (filteredValidWots l) :=
  match h : WidthBook.decode l y with
  | none => none
  | some w => some ⟨w, ((WidthBook.some_iff l y w).mp h).2⟩

theorem filteredDecodeValidWots_eq_none_iff (l : Nat) (y : BitVec 256) :
    filteredDecodeValidWots l y = none ↔ WidthBook.decode l y = none := by
  unfold filteredDecodeValidWots
  split <;> simp_all

theorem filteredDecodeValidWots_eq_some_iff (l : Nat) (y : BitVec 256) (v : filteredValidWots l) :
    filteredDecodeValidWots l y = some v ↔ WidthBook.decode l y = some v.1 := by
  unfold filteredDecodeValidWots
  split
  · next h => simp [h]
  · next w h =>
    simp only [h, Option.some.injEq]
    exact ⟨fun hv => congrArg Subtype.val hv, fun hw => Subtype.ext hw⟩

theorem filteredDecodeValidWots_reencodeWots (l : Nat) (y : BitVec 256) (v v0 : filteredValidWots l)
    (_hy : filteredDecodeValidWots l y = some v0) :
    filteredDecodeValidWots l (filteredReencodeWots l y v) = some v := by
  rw [filteredDecodeValidWots_eq_some_iff, WidthBook.some_iff]
  unfold filteredReencodeWots
  exact ⟨extractLo_combinePrfAns _ _, v.2⟩

theorem filteredFirstSome_decodeWots_eq_map (l : Nat) (M : Nat) (raw : Fin M → BitVec 256) :
    firstSome (WidthBook.decode l) M raw = (fun p => (p.1, p.2.1)) <$> firstSome (filteredDecodeValidWots l) M raw := by
  induction M with
  | zero => rfl
  | succ M ih =>
    unfold firstSome
    cases h : WidthBook.decode l (raw 0) with
    | none =>
      have hv : filteredDecodeValidWots l (raw 0) = none := (filteredDecodeValidWots_eq_none_iff l _).mpr h
      rw [hv, ih (fun i => raw i.succ)]
      cases firstSome (filteredDecodeValidWots l) M (fun i => raw i.succ) <;> rfl
    | some w =>
      have hv : filteredDecodeValidWots l (raw 0) = some ⟨w, ((WidthBook.some_iff l _ _).mp h).2⟩ :=
        (filteredDecodeValidWots_eq_some_iff l _ _).mpr h
      rw [hv]; rfl

theorem filteredInSearchPrefix_decodeWots_iff (l : Nat) (M : Nat) (raw : Fin M → BitVec 256) (c : Nat) :
    inSearchPrefix (WidthBook.decode l) M raw c ↔ inSearchPrefix (filteredDecodeValidWots l) M raw c := by
  unfold inSearchPrefix
  apply exists_congr; intro hc
  apply forall_congr'; intro c'
  apply forall_congr'; intro hc'
  exact (filteredDecodeValidWots_eq_none_iff l _).symm

theorem filteredPatchWots_law (l : Nat) (M : Nat) :
    𝒮[sampleVec M >>= fun raw => filteredSampleValidWots l >>= fun v =>
      pure (patchAt (filteredDecodeValidWots l) (filteredReencodeWots l) M raw v)] =
    𝒮[sampleVec M] := by
  apply patchAt_law (filteredDecodeValidWots l) (filteredReencodeWots l) (filteredSampleValidWots l) (filteredProbFailure_sampleValidWots l)
  apply evalSPMF_ext; intro z
  rw [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 256]
  have hu256 : ∀ y : BitVec 256, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((2 ^ 256 : Nat) : ENNReal)⁻¹ :=
    fun y => by rw [probOutput_uniformSample, card_bitVec_any 256]
  simp_rw [hu256]
  cases hz : filteredDecodeValidWots l z with
  | none =>
    trans (∑' y : BitVec 256, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * if y = z then 1 else 0)
    · apply tsum_congr; intro y; congr 1
      cases hy : filteredDecodeValidWots l y with
      | none =>
        dsimp only
        rw [probOutput_bind_eq_tsum]
        by_cases hyz : y = z
        · subst hyz
          simp only [probOutput_pure, ↓reduceIte, mul_one,
            tsum_probOutput_of_probFailure_zero (filteredSampleValidWots l) (filteredProbFailure_sampleValidWots l)]
        · rw [if_neg hyz]
          exact ENNReal.tsum_eq_zero.mpr fun v => by rw [probOutput_pure, if_neg (Ne.symm hyz), mul_zero]
      | some v0 =>
        dsimp only
        have hne : ∀ v : filteredValidWots l, z ≠ filteredReencodeWots l y v := fun v heq => by
          have := filteredDecodeValidWots_reencodeWots l y v v0 hy
          rw [← heq, hz] at this
          cases this
        have hyz : y ≠ z := fun heq => by rw [heq, hz] at hy; cases hy
        rw [if_neg hyz, probOutput_bind_eq_tsum]
        exact ENNReal.tsum_eq_zero.mpr fun v => by rw [probOutput_pure, if_neg (hne v), mul_zero]
    rw [tsum_eq_single z (fun y hy => by simp [hy])]
    simp
  | some vZ =>
    have hloZ : z.extractLsb' 0 128 = encodeWots l vZ.1 :=
      ((WidthBook.some_iff l z vZ.1).mp ((filteredDecodeValidWots_eq_some_iff l z vZ).mp hz)).1
    trans (∑' y : BitVec 256, ((2 ^ 256 : Nat) : ENNReal)⁻¹ *
      if (filteredDecodeValidWots l y).isSome ∧ y.extractLsb' 128 128 = z.extractLsb' 128 128 then
        Pr[= vZ | filteredSampleValidWots l]
      else 0)
    · apply tsum_congr; intro y; congr 1
      cases hy : filteredDecodeValidWots l y with
      | none =>
        dsimp only
        have hyz : z ≠ y := fun heq => by rw [heq, hy] at hz; cases hz
        rw [if_neg (by simp), probOutput_bind_eq_tsum]
        exact ENNReal.tsum_eq_zero.mpr fun v => by rw [probOutput_pure, if_neg hyz, mul_zero]
      | some vY =>
        dsimp only
        rw [probOutput_bind_eq_tsum]
        by_cases hhi : y.extractLsb' 128 128 = z.extractLsb' 128 128
        · rw [if_pos ⟨rfl, hhi⟩, tsum_eq_single vZ]
          · have hre : filteredReencodeWots l y vZ = z := by
              unfold filteredReencodeWots
              rw [hhi, ← hloZ]
              apply BitVec.eq_of_getLsbD_eq; intro i hi'
              simp only [combinePrfAns, BitVec.getLsbD_append]
              by_cases h128 : i < 128
              · simp [h128]
              · simp [h128, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
            simp [hre]
          · intro v hne
            have hnez : z ≠ filteredReencodeWots l y v := fun heq => by
              have hlo := congrArg (fun a => a.extractLsb' 0 128) heq
              unfold filteredReencodeWots at hlo
              rw [hloZ, extractLo_combinePrfAns] at hlo
              exact hne (Subtype.ext (encodeWots_inj l vZ.2.1 v.2.1 hlo).symm)
            rw [probOutput_pure, if_neg hnez, mul_zero]
        · rw [if_neg (fun h => hhi h.2)]
          refine ENNReal.tsum_eq_zero.mpr fun v => ?_
          have hnez : z ≠ filteredReencodeWots l y v := fun heq => by
            have := congrArg (fun a => a.extractLsb' 128 128) heq
            unfold filteredReencodeWots at this
            rw [extractHi_combinePrfAns] at this
            exact hhi this.symm
          rw [probOutput_pure, if_neg hnez, mul_zero]
    let split128 : BitVec 256 ≃ BitVec 128 × BitVec 128 :=
      { toFun := fun a => (a.extractLsb' 0 128, a.extractLsb' 128 128)
        invFun := fun p => combinePrfAns p.1 p.2
        left_inv := fun a => by
          apply BitVec.eq_of_getLsbD_eq; intro i hi'
          simp only [combinePrfAns, BitVec.getLsbD_append]
          by_cases h128 : i < 128
          · simp [h128]
          · simp [h128, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
        right_inv := fun ⟨lo, hi⟩ => by simp }
    rw [← Equiv.tsum_eq split128.symm, ENNReal.tsum_prod', ENNReal.tsum_comm,
        tsum_eq_single (z.extractLsb' 128 128)]
    · have hsumLo :
          (∑' lo : BitVec 128,
            ((2 ^ 256 : Nat) : ENNReal)⁻¹ *
              if (filteredDecodeValidWots l (combinePrfAns lo (z.extractLsb' 128 128))).isSome ∧
                 (combinePrfAns lo (z.extractLsb' 128 128)).extractLsb' 128 128 = z.extractLsb' 128 128
              then Pr[= vZ | filteredSampleValidWots l] else 0) =
          ∑' v : filteredValidWots l, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * Pr[= v | filteredSampleValidWots l] := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun v => encodeWots l v.1.1) ?_ ?_ ?_
        · intro v1 v2 heq
          exact Subtype.ext (Subtype.ext (encodeWots_inj l v1.1.2.1 v2.1.2.1 heq))
        · intro lo hlo
          have hcond : (filteredDecodeValidWots l (combinePrfAns lo (z.extractLsb' 128 128))).isSome := by
            by_contra hnot
            apply hlo
            simp [hnot]
          cases hd : filteredDecodeValidWots l (combinePrfAns lo (z.extractLsb' 128 128)) with
          | none => rw [hd] at hcond; cases hcond
          | some v =>
            have hdec := (WidthBook.some_iff l _ v.1).mp ((filteredDecodeValidWots_eq_some_iff l _ v).mp hd)
            rw [extractLo_combinePrfAns] at hdec
            refine ⟨⟨v, ?_⟩, hdec.1.symm⟩
            simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
            refine ⟨ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _), ?_⟩
            rw [filteredProbOutput_sampleValidWots l v]
            exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (WidthBook.N l))
        · intro v
          have hdec : filteredDecodeValidWots l (combinePrfAns (encodeWots l v.1.1) (z.extractLsb' 128 128)) = some v.1 := by
            rw [filteredDecodeValidWots_eq_some_iff, WidthBook.some_iff]
            exact ⟨extractLo_combinePrfAns _ _, v.1.2⟩
          simp only [hdec, Option.isSome_some, extractHi_combinePrfAns, and_self, ↓reduceIte]
          rw [filteredProbOutput_sampleValidWots l vZ, filteredProbOutput_sampleValidWots l v.1]
      change (∑' lo : BitVec 128,
            ((2 ^ 256 : Nat) : ENNReal)⁻¹ *
              if (filteredDecodeValidWots l (combinePrfAns lo (z.extractLsb' 128 128))).isSome ∧
                 (combinePrfAns lo (z.extractLsb' 128 128)).extractLsb' 128 128 = z.extractLsb' 128 128
              then Pr[= vZ | filteredSampleValidWots l] else 0) = _
      rw [hsumLo, ENNReal.tsum_mul_left,
        tsum_probOutput_of_probFailure_zero (filteredSampleValidWots l) (filteredProbFailure_sampleValidWots l), mul_one]
    · intro hi hne
      refine ENNReal.tsum_eq_zero.mpr fun lo => by simp [split128, hne]

/-- Patch the `htSearchCap mWots w.l.val`-prefix inside `Fin mWots → BitVec 256`. -/
def filteredPatchWotsPrefix (w : WotsLeaf) (mWots : Nat) (raw : Fin mWots → BitVec 256)
    (tgt : filteredValidWots w.l.val) : Fin mWots → BitVec 256 :=
  vecPatch (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw
    (patchAt (filteredDecodeValidWots w.l.val) (filteredReencodeWots w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) tgt)

theorem filteredPatchWotsPrefix_law (w : WotsLeaf) (mWots : Nat) :
    𝒮[sampleVec mWots >>= fun raw => filteredSampleValidWots w.l.val >>= fun v =>
      pure (filteredPatchWotsPrefix w mWots raw v)] =
    𝒮[sampleVec mWots] := by
  let k := htSearchCap mWots w.l.val
  have hk : k ≤ mWots := htSearchCap_le mWots w.l.val
  rw [← evalSPMF_bind_left (sampleVec_split_merge k mWots hk)]
  simp only [bind_assoc, pure_bind]
  have hswap : ∀ (a : Fin k → BitVec 256),
      𝒮[sampleVec (mWots - k) >>= fun b => filteredSampleValidWots w.l.val >>= fun v =>
        pure (filteredPatchWotsPrefix w mWots (vecMerge k hk a b) v)] =
      𝒮[filteredSampleValidWots w.l.val >>= fun v => sampleVec (mWots - k) >>= fun b =>
        pure (vecMerge k hk (patchAt (filteredDecodeValidWots w.l.val) (filteredReencodeWots w.l.val) k a v) b)] := by
    intro a
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr' _; intro v
    apply evalSPMF_bind_congr' _; intro b
    simp only [filteredPatchWotsPrefix, k, vecPrefix_vecMerge, vecPatch_vecMerge]
  have hStep :
      𝒮[sampleVec k >>= fun a => sampleVec (mWots - k) >>= fun b =>
          filteredSampleValidWots w.l.val >>= fun v =>
            pure (filteredPatchWotsPrefix w mWots (vecMerge k hk a b) v)] =
      𝒮[sampleVec k >>= fun a => filteredSampleValidWots w.l.val >>= fun v =>
          sampleVec (mWots - k) >>= fun b =>
            pure (vecMerge k hk (patchAt (filteredDecodeValidWots w.l.val) (filteredReencodeWots w.l.val) k a v) b)] := by
    apply evalSPMF_bind_congr' _; intro a; exact hswap a
  rw [hStep]
  have hOuter :
      𝒮[sampleVec k >>= fun a => filteredSampleValidWots w.l.val >>= fun v =>
        sampleVec (mWots - k) >>= fun b =>
          pure (vecMerge k hk (patchAt (filteredDecodeValidWots w.l.val) (filteredReencodeWots w.l.val) k a v) b)] =
      𝒮[(sampleVec k >>= fun a => filteredSampleValidWots w.l.val >>= fun v =>
          pure (patchAt (filteredDecodeValidWots w.l.val) (filteredReencodeWots w.l.val) k a v)) >>= fun p =>
        sampleVec (mWots - k) >>= fun b => pure (vecMerge k hk p b)] := by
    simp only [bind_assoc, pure_bind]
  rw [hOuter, evalSPMF_bind_left (filteredPatchWots_law w.l.val k), sampleVec_split_merge k mWots hk]

end ShrincsGolfCandidate.Bgs4.WidthWotsPatch
