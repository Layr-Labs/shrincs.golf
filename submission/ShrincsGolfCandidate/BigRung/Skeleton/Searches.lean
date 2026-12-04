/-
PLANNING SKELETON (ARCH stream). Never submitted. No `sorry` in this file.

Second level of the completeness field: `SearchFailureBound` (the table statement that
`Certificate.completeness_of` consumes) is derived from the abstract retry-loop lemmas of
`BigRung/Grind` (KT-1: `probEvent_table_adaptiveSearchFails`, `probEvent_table_exists_le`) and four
scheme facts, `SearchFacts`. This is where the kill test's finite oracle domain meets the contract's
infinite one: the domain is the finite table `↥D` of `LazyEager`, any `D ⊇ oneBlockQueries`.

The three requirements of `notes/KILLTEST-GRIND.md` become:
* the counter is injective in the input: `SearchFacts.counter_injective`;
* a search's inputs lie in its own domain: `searchInput_inDomain` (proved here, by construction);
* the inputs depend only on answers outside that domain: for the digest search this is proved here
  (the randomizer is the answer to a two-block input, the domain has one-block inputs only); for a layer
  search it is `SearchFacts.layerMessage_local`.
-/
import ShrincsGolfCandidate.BigRung.Grind.SearchAdaptive
import ShrincsGolfCandidate.BigRung.Skeleton.Certificate

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf OracleComp OracleSpec ENNReal
open ShrincsGolfCandidate.BigRung.Grind (AdaptiveInputs SearchFails rejectRate)

/-- The oracle inputs a search may ever ask: for a message, the MDIG inputs with that message (any
counter, any randomizer); for a one-time key, the ODIG inputs with its layer and index (any counter, any
signed value). -/
def InSearchDomain : SearchId → Query → Prop
  | .inl msg, q => ∃ (ctr : BitVec 56) (r : BitVec 128), q = mdigQuery ctr r msg
  | .inr key, q => ∃ (ctr : BitVec 64) (m : BitVec 128),
      q = odigQuery key.1 (BitVec.ofNat 40 key.2.val) ctr m

theorem searchInput_inDomain (hash : Hash) (sk : SecretKey) (s : SearchId) (ctr : ℕ) :
    InSearchDomain s (searchInput hash sk s ctr) := by
  cases s with
  | inl msg => exact ⟨_, _, rfl⟩
  | inr key => exact ⟨_, _, rfl⟩

/-- Every input of a search domain is a one-block input. -/
theorem InSearchDomain.oneBlock {s : SearchId} {q : Query} (h : InSearchDomain s q) : q.1 = 0 := by
  cases s with
  | inl msg => obtain ⟨_, _, rfl⟩ := h; rfl
  | inr key => obtain ⟨_, _, rfl⟩ := h; rfl

/-- The RAND input has two blocks: it is in no search domain. -/
theorem randQuery_not_inDomain (sk : SecretKey) (msg : Message) (s : SearchId) :
    ¬ InSearchDomain s (randQuery sk msg) := fun h => by
  have := h.oneBlock
  simp [randQuery, twoBlocks] at this

/-- A layer-digest input of some one-time key (class ODIG, tag 5). -/
def IsLayerDigestQuery (q : Query) : Prop := ∃ key : LayerKey, InSearchDomain (.inr key) q

/-- Rejection probability of one digest try: `1 - g`, `g = tau |C|^4 / 2^180 = 2^-16.0135`. -/
noncomputable def digestRejectBound : ℝ≥0∞ := 1 - (ADMISSIBLE_NUM : ℝ≥0∞) / ADMISSIBLE_DEN

/-- Rejection probability of one layer-digest try of layer `i`: `1 - N_i / 2^128`. -/
noncomputable def layerRejectBound (i : Fin LAYERS) : ℝ≥0∞ := 1 - (layerCodewords i : ℝ≥0∞) / 2 ^ 128

/-- Per-try rejection probability that the certificate uses for each search. -/
noncomputable def rejectBound : SearchId → ℝ≥0∞
  | .inl _ => digestRejectBound
  | .inr key => layerRejectBound key.1

/-- The scheme facts behind the table failure bound. -/
structure SearchFacts : Prop where
  /-- Distinct tries of one search ask distinct inputs (the counter field is wide enough:
  SPEC 3, bytes 1-7 of MDIG and 8-15 of ODIG). Owner: SPEC (oracle framing). -/
  counter_injective :
    ∀ (hash : Hash) (sk : SecretKey) (s : SearchId) (a b : ℕ), a < cutoff s → b < cutoff s →
      searchInput hash sk s a = searchInput hash sk s b → a = b
  /-- The value a one-time key signs does not depend on any layer-digest answer (it is built from calls
  of classes 1-4 and 6-12 only). Owner: SPEC (honest structure). -/
  layerMessage_local :
    ∀ (hash hash' : Hash) (sk : SecretKey) (key : LayerKey),
      (∀ q, ¬ IsLayerDigestQuery q → hash q = hash' q) →
        layerMessage hash sk key = layerMessage hash' sk key
  /-- One uniform answer is rejected with probability at most `rejectBound` (exactly that: the admissible
  digests are a product of bit-field ranges, the accepted layer answers are in bijection with the
  exact-sum codewords). Owner: SPEC (codecs). -/
  rate : ∀ s : SearchId, rejectRate (Accepts s) ≤ rejectBound s
  /-- The union bound over `2^256` digest searches and `2^39 + 2^29 + 2^19 + 2^9` layer searches
  (`2^-190.6`). Owner: NUM. -/
  numeric : ∑ s : SearchId, rejectBound s ^ cutoff s ≤ FAILURE

section derivation

variable {D : Finset Query}

/-- The domain of a search inside the table. -/
noncomputable def searchDomain (D : Finset Query) (s : SearchId) : Finset ↥D := by
  classical
  exact Finset.univ.filter fun q : ↥D => InSearchDomain s q.1

theorem mem_searchDomain {s : SearchId} {q : ↥D} : q ∈ searchDomain D s ↔ InSearchDomain s q.1 := by
  classical
  simp [searchDomain]

/-- Tables that agree outside a search domain give hash functions that agree outside it. -/
theorem tableHash_agree {s : SearchId} {g g' : Table D}
    (h : ∀ x, x ∉ searchDomain D s → g x = g' x) (q : Query) (hq : ¬ InSearchDomain s q) :
    tableHash D g q = tableHash D g' q := by
  unfold tableHash
  by_cases hm : q ∈ D
  · rw [dif_pos hm, dif_pos hm]
    exact h ⟨q, hm⟩ (fun hmem => hq (mem_searchDomain.mp hmem))
  · rw [dif_neg hm, dif_neg hm]

/-- The inputs of a search do not change when the table changes inside the search's own domain. -/
theorem searchInput_outside (facts : SearchFacts) (sk : SecretKey) (s : SearchId) {g g' : Table D}
    (h : ∀ x, x ∉ searchDomain D s → g x = g' x) :
    searchInput (tableHash D g) sk s = searchInput (tableHash D g') sk s := by
  funext ctr
  cases s with
  | inl msg =>
      have hr : randomizer (tableHash D g) sk msg = randomizer (tableHash D g') sk msg := by
        unfold randomizer
        rw [tableHash_agree h _ (randQuery_not_inDomain sk msg _)]
      simp only [searchInput, hr]
  | inr key =>
      have hm := facts.layerMessage_local (tableHash D g) (tableHash D g') sk key
        (fun q hq => tableHash_agree h q (fun hin => hq ⟨key, hin⟩))
      simp only [searchInput, hm]

/-- A search of the scheme as a search of the kill test, on the table `↥D`. -/
noncomputable def adaptiveInputs (facts : SearchFacts) (hD : oneBlockQueries ⊆ D) (sk : SecretKey)
    (s : SearchId) : AdaptiveInputs (R := BitVec 256) (searchDomain D s) (cutoff s) where
  inputs g i := ⟨searchInput (tableHash D g) sk s i.val, hD (searchInput_mem _ sk s i.val)⟩
  injective g i j hij := by
    apply Fin.ext
    exact facts.counter_injective _ sk s i.val j.val i.isLt j.isLt (congrArg Subtype.val hij)
  mem g i := mem_searchDomain.mpr (searchInput_inDomain _ sk s i.val)
  outside g g' h := by
    funext i
    apply Subtype.ext
    exact congrFun (searchInput_outside facts sk s h) i.val

/-- "The search succeeds under the table's hash function" is "the kill test's search does not fail". -/
theorem searchSucceeds_iff (facts : SearchFacts) (hD : oneBlockQueries ⊆ D) (sk : SecretKey)
    (s : SearchId) (g : Table D) :
    SearchSucceeds (tableHash D g) sk s ↔
      ¬ SearchFails ((adaptiveInputs facts hD sk s).inputs g) (Accepts s) g := by
  have hval (ctr : ℕ) : tableHash D g (searchInput (tableHash D g) sk s ctr) =
      g ⟨searchInput (tableHash D g) sk s ctr, hD (searchInput_mem _ sk s ctr)⟩ := by
    unfold tableHash
    rw [dif_pos (hD (searchInput_mem _ sk s ctr))]
  unfold SearchSucceeds TryAccepted SearchFails
  constructor
  · rintro ⟨ctr, hlt, hacc⟩ hall
    refine hall ⟨ctr, hlt⟩ ?_
    change Accepts s (g ⟨_, _⟩)
    rw [← hval]
    exact hacc
  · intro hnot
    by_contra hno
    apply hnot
    intro i hacc
    apply hno
    refine ⟨i.val, i.isLt, ?_⟩
    rw [hval]
    exact hacc

/-- **Completeness, table form, from KT-1.** -/
theorem searchFailureBound_of (facts : SearchFacts) : SearchFailureBound := by
  classical
  intro sk D hD
  have hmono : Pr[fun g => ∃ s, ¬ SearchSucceeds (tableHash D g) sk s | sampleTable D] ≤
      Pr[fun g : Table D => ∃ s, SearchFails ((adaptiveInputs facts hD sk s).inputs g) (Accepts s) g |
        ($ᵗ (Table D) : ProbComp (Table D))] := by
    apply probEvent_mono
    rintro g - ⟨s, hs⟩
    exact ⟨s, by_contra fun hn => hs ((searchSucceeds_iff facts hD sk s g).mpr hn)⟩
  refine hmono.trans ?_
  refine (Grind.probEvent_table_exists_le
    (fun s (g : Table D) => SearchFails ((adaptiveInputs facts hD sk s).inputs g) (Accepts s) g)).trans ?_
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) facts.numeric
  rw [Grind.probEvent_table_adaptiveSearchFails (adaptiveInputs facts hD sk s) (Accepts s)]
  exact pow_le_pow_left' (by convert facts.rate s) _

end derivation

end ShrincsGolfCandidate.BigRung.Skeleton

#print axioms ShrincsGolfCandidate.BigRung.Skeleton.searchFailureBound_of
