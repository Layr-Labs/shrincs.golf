/-
Stream PROB. Gap (ii) of the plan: independence of the five sequential retry loops of one signing run,
for the exponential moment of their tries, on a uniform table.

`triesMoment_of` proves the skeleton's `TriesMoment` from
* `LayerMessageLocal` (= the field `SearchFacts.layerMessage_local`): the value a one-time key signs
  does not depend on any layer-digest answer;
* the per-try rejection rates of the codecs (`Rates.RateFacts`, equalities);
* `ρ z < 1` for each of the five rates (numeric, `Num.BudgetNumeric`).

Proof: `signTries ≤ tD + Σ_i tL_i` pointwise, where `tL_i` is the tries of the layer-`i` search of the key
that the first accepted digest selects (the counter `0` when the digest search fails: the bound is then
`tD = 2^25 ≤ tD + ...`). The layer-`i` search is ONE adaptive search of `BigRung/Grind` on the domain
"every ODIG input of layer `i`" (`Framing.LayerDom i`): its key and signed value depend on the RAND answer,
the MDIG answers and (by `LayerMessageLocal`) on no layer-digest answer, all outside that domain. The digest
tries ignore the layer domains (RAND has two blocks, MDIG has tag 14); the layer-`j` tries ignore the
layer-`i` domain for `j ≠ i` (byte 1 of ODIG is the layer). `Grind.MomentTable.expectedValue_prod_pow_tries_le`
then peels the four layer searches and finally the digest search.
-/
import ShrincsGolfCandidate.BigRung.Grind.MomentTable
import ShrincsGolfCandidate.BigRung.Prob.Framing
import ShrincsGolfCandidate.BigRung.Skeleton.Moment

namespace ShrincsGolfCandidate.BigRung.Prob

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist ShrincsGolfCandidate.BigRung.Skeleton
open ShrincsGolfCandidate.BigRung.Grind (AdaptiveInputs rejectRate)
open ShrincsGolfCandidate.BigRung.Grind.MomentTable (RejectedPrefix)

/-- **Locality of the signed values** (exactly `SearchFacts.layerMessage_local`): the 16-byte value a
one-time key signs does not change when the hash function changes only on layer-digest inputs.
Owner: SPEC-B (honest structure). -/
def LayerMessageLocal : Prop :=
  ∀ (hash hash' : Hash) (sk : SecretKey) (key : LayerKey),
    (∀ q, ¬ IsLayerDigestQuery q → hash q = hash' q) →
      layerMessage hash sk key = layerMessage hash' sk key

/-! ### One search is determined by its inputs and the answers there -/

theorem tryAccepted_congr {hash hash' : Hash} {sk : SecretKey} {s : SearchId}
    (hin : searchInput hash sk s = searchInput hash' sk s)
    (hval : ∀ ctr, hash (searchInput hash sk s ctr) = hash' (searchInput hash sk s ctr)) :
    TryAccepted hash sk s = TryAccepted hash' sk s := by
  funext ctr
  unfold TryAccepted
  rw [← hin, hval]

theorem acceptedCounter_congr {hash hash' : Hash} {sk : SecretKey} {s : SearchId}
    (hin : searchInput hash sk s = searchInput hash' sk s)
    (hval : ∀ ctr, hash (searchInput hash sk s ctr) = hash' (searchInput hash sk s ctr)) :
    acceptedCounter hash sk s = acceptedCounter hash' sk s := by
  have h := tryAccepted_congr hin hval
  unfold acceptedCounter SearchSucceeds
  rw [h]

theorem tries_congr {hash hash' : Hash} {sk : SecretKey} {s : SearchId}
    (hin : searchInput hash sk s = searchInput hash' sk s)
    (hval : ∀ ctr, hash (searchInput hash sk s ctr) = hash' (searchInput hash sk s ctr)) :
    tries hash sk s = tries hash' sk s := by
  unfold tries
  rw [acceptedCounter_congr hin hval]

/-- `tries` exceeds `k` only if `k` is below the cutoff and the first `k` tries are rejected. -/
theorem lt_tries {hash : Hash} {sk : SecretKey} {s : SearchId} {k : ℕ} (h : k < tries hash sk s) :
    k < cutoff s ∧ ∀ j < k, ¬ Accepts s (hash (searchInput hash sk s j)) := by
  classical
  by_cases hs : SearchSucceeds hash sk s
  · unfold tries acceptedCounter at h
    rw [dif_pos hs] at h
    dsimp only at h
    have hspec := Nat.find_spec hs
    refine ⟨by have := hspec.1; omega, fun j hj hacc => ?_⟩
    exact Nat.find_min hs (by omega) ⟨by have := hspec.1; omega, hacc⟩
  · unfold tries acceptedCounter at h
    rw [dif_neg hs] at h
    dsimp only at h
    exact ⟨h, fun j hj hacc => hs ⟨j, by omega, hacc⟩⟩

/-! ### The searches of one signing run -/

section run

variable (sk : SecretKey) (msg : Message)

/-- The accepted digest counter, `0` when the digest search fails. -/
noncomputable def digestCounter (hash : Hash) : ℕ := (acceptedCounter hash sk (.inl msg)).getD 0

/-- The key of layer `i` on the path the accepted digest selects. -/
noncomputable def pathKeyOf (hash : Hash) (i : Fin LAYERS) : LayerKey :=
  pathKey (digestIndex (hash (searchInput hash sk (.inl msg) (digestCounter sk msg hash)))) i

theorem pathKeyOf_fst (hash : Hash) (i : Fin LAYERS) : (pathKeyOf sk msg hash i).1 = i := rfl

/-- Tries of the layer-`i` search of the run. -/
noncomputable def layerTries (hash : Hash) (i : Fin LAYERS) : ℕ :=
  tries hash sk (.inr (pathKeyOf sk msg hash i))

/-- The tries of a signing run are at most the digest tries plus the four layer tries. -/
theorem signTries_le (hash : Hash) :
    signTries hash sk msg ≤ tries hash sk (.inl msg) + ∑ i, layerTries sk msg hash i := by
  unfold signTries
  cases hc : acceptedCounter hash sk (.inl msg) with
  | none =>
    have ht : tries hash sk (.inl msg) = DIGEST_CUTOFF := by
      unfold tries
      rw [hc]
      rfl
    dsimp only
    rw [ht]
    exact Nat.le_add_right _ _
  | some ctr =>
    have ht : tries hash sk (.inl msg) = ctr + 1 := by
      unfold tries
      rw [hc]
    have hd : digestCounter sk msg hash = ctr := by
      simp only [digestCounter, hc, Option.getD_some]
    dsimp only
    rw [ht]
    unfold layerTries pathKeyOf
    rw [hd]

variable {sk msg}

/-- The digest search, its tries and the keys it selects ignore the layer-`i` domain. -/
theorem digest_invariant {i : Fin LAYERS} {hash hash' : Hash}
    (hag : ∀ q, ¬ LayerDom i q → hash q = hash' q) :
    searchInput hash sk (.inl msg) = searchInput hash' sk (.inl msg) ∧
      tries hash sk (.inl msg) = tries hash' sk (.inl msg) ∧
      pathKeyOf sk msg hash = pathKeyOf sk msg hash' := by
  have hr : randomizer hash sk msg = randomizer hash' sk msg := by
    unfold randomizer
    rw [hag _ (not_layerDom_randQuery i sk msg)]
  have hin : searchInput hash sk (.inl msg) = searchInput hash' sk (.inl msg) := by
    funext c
    simp only [searchInput, hr]
  have hval : ∀ c, hash (searchInput hash sk (.inl msg) c) = hash' (searchInput hash sk (.inl msg) c) :=
    fun c => hag _ (not_layerDom_digestInput i hash sk msg c)
  have hac := acceptedCounter_congr hin hval
  refine ⟨hin, tries_congr hin hval, ?_⟩
  funext j
  unfold pathKeyOf digestCounter
  rw [hac, ← hin, hval]

/-- The signed values ignore the layer-`i` domain. -/
theorem layerMessage_invariant (loc : LayerMessageLocal) {i : Fin LAYERS} {hash hash' : Hash}
    (hag : ∀ q, ¬ LayerDom i q → hash q = hash' q) (key : LayerKey) :
    layerMessage hash sk key = layerMessage hash' sk key :=
  loc hash hash' sk key (fun q hq => hag q (fun hd => hq hd.isLayerDigest))

/-- The inputs of the layer-`j` search of the run ignore the layer-`i` domain, whatever `j`. -/
theorem layerInput_invariant (loc : LayerMessageLocal) {i j : Fin LAYERS} {hash hash' : Hash}
    (hag : ∀ q, ¬ LayerDom i q → hash q = hash' q) :
    searchInput hash sk (.inr (pathKeyOf sk msg hash j)) =
      searchInput hash' sk (.inr (pathKeyOf sk msg hash' j)) := by
  rw [(digest_invariant (sk := sk) (msg := msg) hag).2.2]
  funext c
  simp only [searchInput, layerMessage_invariant loc hag]

/-- The layer-`j` tries ignore the layer-`i` domain for `j ≠ i`. -/
theorem layerTries_invariant (loc : LayerMessageLocal) {i j : Fin LAYERS} (hij : j ≠ i) {hash hash' : Hash}
    (hag : ∀ q, ¬ LayerDom i q → hash q = hash' q) :
    layerTries sk msg hash j = layerTries sk msg hash' j := by
  have hk := (digest_invariant (sk := sk) (msg := msg) hag).2.2
  have hin := layerInput_invariant (sk := sk) (msg := msg) (j := j) loc hag
  unfold layerTries
  rw [← hk] at hin ⊢
  exact tries_congr hin fun c => hag _ (not_layerDom_layerInput hash sk _ hij c)

end run

/-! ### On the table -/

section table

variable {D : Finset Query}

/-- The layer-`i` domain inside the table. -/
noncomputable def layerDomain (D : Finset Query) (i : Fin LAYERS) : Finset ↥D := by
  classical
  exact Finset.univ.filter fun q : ↥D => LayerDom i q.1

theorem mem_layerDomain {i : Fin LAYERS} {q : ↥D} : q ∈ layerDomain D i ↔ LayerDom i q.1 := by
  classical
  simp [layerDomain]

theorem tableHash_agree_layer {i : Fin LAYERS} {g g' : Table D}
    (h : ∀ x, x ∉ layerDomain D i → g x = g' x) (q : Query) (hq : ¬ LayerDom i q) :
    tableHash D g q = tableHash D g' q := by
  unfold tableHash
  by_cases hm : q ∈ D
  · rw [dif_pos hm, dif_pos hm]
    exact h ⟨q, hm⟩ (fun hmem => hq (mem_layerDomain.mp hmem))
  · rw [dif_neg hm, dif_neg hm]

theorem tableHash_of_mem (g : Table D) {q : Query} (hq : q ∈ D) : tableHash D g q = g ⟨q, hq⟩ := by
  unfold tableHash
  rw [dif_pos hq]

variable (sk : SecretKey) (msg : Message)

/-- The digest search of the run, as an adaptive search of the kill test. -/
noncomputable def digestSearch (hD : oneBlockQueries ⊆ D) :
    AdaptiveInputs (R := BitVec 256) (searchDomain D (.inl msg)) (cutoff (.inl msg)) where
  inputs g j := ⟨searchInput (tableHash D g) sk (.inl msg) j.val, hD (searchInput_mem _ sk _ j.val)⟩
  injective g j j' h := Fin.ext
    (counter_injective _ sk _ j.val j'.val j.isLt j'.isLt (congrArg Subtype.val h))
  mem g j := mem_searchDomain.mpr (searchInput_inDomain _ sk _ j.val)
  outside g g' h := by
    have hr : randomizer (tableHash D g) sk msg = randomizer (tableHash D g') sk msg := by
      unfold randomizer
      rw [tableHash_agree h _ (randQuery_not_inDomain sk msg _)]
    funext j
    apply Subtype.ext
    simp only [searchInput, hr]

/-- The layer-`i` search of the run (key chosen by the accepted digest), as an adaptive search of the
kill test on the whole layer-`i` domain. -/
noncomputable def layerSearch (hD : oneBlockQueries ⊆ D) (loc : LayerMessageLocal) (i : Fin LAYERS) :
    AdaptiveInputs (R := BitVec 256) (layerDomain D i) LAYER_CUTOFF where
  inputs g j := ⟨searchInput (tableHash D g) sk (.inr (pathKeyOf sk msg (tableHash D g) i)) j.val,
    hD (searchInput_mem _ sk _ j.val)⟩
  injective g j j' h := Fin.ext
    (counter_injective _ sk (.inr _) j.val j'.val j.isLt j'.isLt (congrArg Subtype.val h))
  mem g j := mem_layerDomain.mpr (layerDom_layerInput (tableHash D g) sk (pathKeyOf sk msg (tableHash D g) i) j.val)
  outside g g' h := by
    funext j
    apply Subtype.ext
    exact congrFun (layerInput_invariant loc (tableHash_agree_layer h)) j.val

theorem digest_htries (hD : oneBlockQueries ⊆ D) (g : Table D) (n : ℕ) (hn : n < tries (tableHash D g) sk (.inl msg)) :
    n < cutoff (.inl msg) ∧ RejectedPrefix (digestSearch sk msg hD) Admissible n g := by
  obtain ⟨hc, hrej⟩ := lt_tries hn
  refine ⟨hc, fun j hj => ?_⟩
  have := hrej j.val hj
  rwa [tableHash_of_mem g (hD (searchInput_mem _ sk _ _))] at this

theorem layer_htries (hD : oneBlockQueries ⊆ D) (loc : LayerMessageLocal) (i : Fin LAYERS) (g : Table D) (n : ℕ)
    (hn : n < layerTries sk msg (tableHash D g) i) :
    n < LAYER_CUTOFF ∧ RejectedPrefix (layerSearch sk msg hD loc i) (LayerAccept (layer i)) n g := by
  obtain ⟨hc, hrej⟩ := lt_tries hn
  refine ⟨hc, fun j hj => ?_⟩
  have := hrej j.val hj
  rwa [tableHash_of_mem g (hD (searchInput_mem _ sk _ _))] at this

/-- **The moment of the five searches of one run, against the codecs' exact rejection rates.** -/
theorem expectedValue_signTries_le (hD : oneBlockQueries ⊆ D) (loc : LayerMessageLocal) (z : ℝ≥0∞) (hz : 1 ≤ z)
    (hqD : rejectRate Admissible * z < 1) (hqL : ∀ i, rejectRate (LayerAccept (layer i)) * z < 1) :
    expectedValue (sampleTable D) (fun g => z ^ signTries (tableHash D g) sk msg) ≤
      Grind.geomFactor (rejectRate Admissible) z *
        ∏ i : Fin LAYERS, Grind.geomFactor (rejectRate (LayerAccept (layer i))) z := by
  have hpoint : ∀ g : Table D, z ^ signTries (tableHash D g) sk msg ≤
      z ^ tries (tableHash D g) sk (.inl msg) * ∏ i, z ^ layerTries sk msg (tableHash D g) i := by
    intro g
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    exact pow_le_pow_right₀ hz (signTries_le sk msg _)
  refine (expectedValue_mono _ hpoint).trans ?_
  exact Grind.MomentTable.expectedValue_prod_pow_tries_le
    (searchDomain D (.inl msg)) (cutoff (.inl msg)) (digestSearch sk msg hD) Admissible
    (layerDomain D) (fun _ => LAYER_CUTOFF) (layerSearch sk msg hD loc) (fun i => LayerAccept (layer i))
    z hz hqD hqL
    (fun g => tries (tableHash D g) sk (.inl msg)) (fun i g => layerTries sk msg (tableHash D g) i)
    (digest_htries sk msg hD) (layer_htries sk msg hD loc)
    (fun k g g' h => (digest_invariant (tableHash_agree_layer h)).2.1)
    (fun k k' hkk' g g' h => layerTries_invariant loc hkk' (tableHash_agree_layer h))

end table

end ShrincsGolfCandidate.BigRung.Prob

#print axioms ShrincsGolfCandidate.BigRung.Prob.expectedValue_signTries_le
