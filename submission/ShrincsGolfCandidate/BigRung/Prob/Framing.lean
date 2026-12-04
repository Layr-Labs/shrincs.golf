/-
Stream PROB. Facts about the oracle framing of the searches (`big/SPEC.md` section 3) that the retry-loop
proofs use, proved from the skeleton's definitions of the MDIG and ODIG inputs:
* the counter is injective in the input below the cutoff (`counter_injective`, the field of
  `SearchFacts` of that name);
* MDIG (tag 14) and ODIG (tag 5) inputs are distinct; ODIG inputs of different layers are distinct
  (byte 1 is the layer), so the layer domains `LayerDom i` are pairwise disjoint and contain no MDIG and
  no RAND input.
-/
import ShrincsGolfCandidate.BigRung.Skeleton.Searches

namespace ShrincsGolfCandidate.BigRung.Prob

open ShrincsGolf ShrincsGolfCandidate.BigRung.Skeleton

theorem append_inj' {w w' : ℕ} {a a' : BitVec w} {b b' : BitVec w'} (h : a ++ b = a' ++ b') :
    a = a' ∧ b = b' := by
  refine ⟨?_, ?_⟩
  · have := congrArg (BitVec.extractLsb' w' w) h
    simpa only [BitVec.extractLsb'_append_eq_left] using this
  · have := congrArg (BitVec.extractLsb' 0 w') h
    simpa only [BitVec.extractLsb'_append_eq_right] using this

theorem mdigQuery_inj {c c' : BitVec 56} {r r' : BitVec 128} {m m' : Message}
    (h : mdigQuery c r m = mdigQuery c' r' m') : c = c' := by
  have h1 := oneBlock_injective h
  exact (append_inj' (append_inj' h1).1).2

theorem odigQuery_ctr_inj {i i' : Fin LAYERS} {q q' : BitVec 40} {c c' : BitVec 64} {m m' : BitVec 128}
    (h : odigQuery i q c m = odigQuery i' q' c' m') : c = c' := by
  have h1 := oneBlock_injective h
  exact (append_inj' (append_inj' (append_inj' (append_inj' (append_inj' h1).1).1).1).1).2

theorem odigQuery_layer_inj {i i' : Fin LAYERS} {q q' : BitVec 40} {c c' : BitVec 64} {m m' : BitVec 128}
    (h : odigQuery i q c m = odigQuery i' q' c' m') : i = i' := by
  have h1 := (append_inj' (append_inj' (oneBlock_injective h)).1).2
  clear h
  revert i i'
  decide

theorem mdigQuery_ne_odigQuery (c : BitVec 56) (r : BitVec 128) (msg : Message) (i : Fin LAYERS)
    (q : BitVec 40) (c' : BitVec 64) (m : BitVec 128) : mdigQuery c r msg ≠ odigQuery i q c' m := by
  intro h
  have h1 := (append_inj' (oneBlock_injective h)).2
  revert h1
  decide

theorem ofNat_inj_of_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : BitVec.ofNat n a = BitVec.ofNat n b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

/-- **Distinct tries of one search ask distinct inputs** (the field `SearchFacts.counter_injective`). -/
theorem counter_injective (hash : Hash) (sk : SecretKey) (s : SearchId) (a b : ℕ) (ha : a < cutoff s)
    (hb : b < cutoff s) (h : searchInput hash sk s a = searchInput hash sk s b) : a = b := by
  cases s with
  | inl msg =>
    have hc : DIGEST_CUTOFF < 2 ^ 56 := by decide
    exact ofNat_inj_of_lt (ha.trans hc) (hb.trans hc) (mdigQuery_inj h)
  | inr key =>
    have hc : LAYER_CUTOFF < 2 ^ 64 := by decide
    exact ofNat_inj_of_lt (ha.trans hc) (hb.trans hc) (odigQuery_ctr_inj h)

/-! ### Layer domains -/

/-- The layer-digest inputs of layer `i` (every key of the layer, every counter, every signed value). -/
def LayerDom (i : Fin LAYERS) (q : Query) : Prop :=
  ∃ key : LayerKey, key.1 = i ∧ InSearchDomain (.inr key) q

theorem LayerDom.isLayerDigest {i : Fin LAYERS} {q : Query} (h : LayerDom i q) : IsLayerDigestQuery q :=
  let ⟨key, _, hk⟩ := h; ⟨key, hk⟩

theorem not_layerDom_randQuery (i : Fin LAYERS) (sk : SecretKey) (msg : Message) :
    ¬ LayerDom i (randQuery sk msg) := fun ⟨key, _, hk⟩ => randQuery_not_inDomain sk msg (.inr key) hk

theorem not_layerDom_mdigQuery (i : Fin LAYERS) (c : BitVec 56) (r : BitVec 128) (msg : Message) :
    ¬ LayerDom i (mdigQuery c r msg) := by
  rintro ⟨key, -, ctr, m, h⟩
  exact mdigQuery_ne_odigQuery _ _ _ _ _ _ _ h

theorem not_layerDom_odigQuery {i j : Fin LAYERS} (hij : j ≠ i) (q : BitVec 40) (c : BitVec 64)
    (m : BitVec 128) : ¬ LayerDom i (odigQuery j q c m) := by
  rintro ⟨key, rfl, ctr, m', h⟩
  exact hij (odigQuery_layer_inj h)

theorem not_layerDom_digestInput (i : Fin LAYERS) (hash : Hash) (sk : SecretKey) (msg : Message) (c : ℕ) :
    ¬ LayerDom i (searchInput hash sk (.inl msg) c) := not_layerDom_mdigQuery _ _ _ _

theorem not_layerDom_layerInput {i : Fin LAYERS} (hash : Hash) (sk : SecretKey) (key : LayerKey)
    (hk : key.1 ≠ i) (c : ℕ) : ¬ LayerDom i (searchInput hash sk (.inr key) c) :=
  not_layerDom_odigQuery hk _ _ _

theorem layerDom_layerInput (hash : Hash) (sk : SecretKey) (key : LayerKey) (c : ℕ) :
    LayerDom key.1 (searchInput hash sk (.inr key) c) :=
  ⟨key, rfl, searchInput_inDomain hash sk (.inr key) c⟩

/-- A digest-search input of message `msg` is in no layer domain and in no other message's domain. -/
theorem not_digestDom_layerInput (msg : Message) (hash : Hash) (sk : SecretKey) (key : LayerKey) (c : ℕ) :
    ¬ InSearchDomain (.inl msg) (searchInput hash sk (.inr key) c) := by
  rintro ⟨ctr, r, h⟩
  exact mdigQuery_ne_odigQuery _ _ _ _ _ _ _ h.symm

end ShrincsGolfCandidate.BigRung.Prob

#print axioms ShrincsGolfCandidate.BigRung.Prob.counter_injective
