/-
SPEC-B: the search family of the skeleton (`Skeleton/Spec.lean`: one message-digest search per message,
one layer-digest search per one-time key) on the real definitions, and the two scheme facts of
`SearchFacts` that belong to the framing and the honest structure:

* `counter_injective`: distinct tries of one search ask distinct inputs (the counter has its own bytes:
  MDIG bytes 1-7, ODIG bytes 8-15, and every counter below the cutoff fits);
* `layerMessage_local`: the value a one-time key signs reads no layer-digest answer.

Also the conditions of `BigRung/Grind/SearchAdaptive.lean`: a search's inputs lie in its own tag domain
(`searchInput_tag`), and the signer's inputs are the skeleton's `searchInput` (`layerInput_eq`,
`digestInput_eq`).
-/
import ShrincsGolfCandidate.BigRung.Skeleton.Searches
import ShrincsGolfCandidate.BigRung.Spec.Program

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Skeleton (SearchId LayerKey cutoff searchInput InSearchDomain
  IsLayerDigestQuery randomizer)

theorem ofNat_inj_of_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

theorem mdigQuery_ctr_inj {c c' : BitVec 56} {r : BitVec 128} {m : Message}
    (h : mdigQuery c r m = mdigQuery c' r m) : c = c' := by
  have h1 := Skeleton.oneBlock_injective h
  exact (BitVec.append_right_inj _).mp ((BitVec.append_left_inj _).mp h1)

theorem odigQuery_ctr_inj {i : ℕ} {q : BitVec 40} {c c' : BitVec 64} {m : BitVec 128}
    (h : odigQueryN i q c m = odigQueryN i q c' m) : c = c' := by
  have h1 := Skeleton.oneBlock_injective h
  have h2 := (BitVec.append_left_inj _).mp ((BitVec.append_left_inj _).mp
    ((BitVec.append_left_inj _).mp ((BitVec.append_left_inj _).mp h1)))
  exact (BitVec.append_right_inj _).mp h2

/-- **Counter injectivity** (`SearchFacts.counter_injective`). -/
theorem counter_injective (hash : Hash) (sk : SecretKey) (s : SearchId) (a b : ℕ)
    (ha : a < cutoff s) (hb : b < cutoff s)
    (h : searchInput hash sk s a = searchInput hash sk s b) : a = b := by
  cases s with
  | inl msg =>
    have hc : a < 2 ^ 56 ∧ b < 2 ^ 56 := by
      simp only [cutoff, Skeleton.DIGEST_CUTOFF, Skeleton.DIGEST_COUNTER_BITS] at ha hb; omega
    exact ofNat_inj_of_lt hc.1 hc.2 (mdigQuery_ctr_inj h)
  | inr key =>
    have hc : a < 2 ^ 64 ∧ b < 2 ^ 64 := by
      simp only [cutoff, Skeleton.LAYER_CUTOFF] at ha hb; omega
    exact ofNat_inj_of_lt hc.1 hc.2 (odigQuery_ctr_inj h)

theorem tagOf_odigQuery (i : ℕ) (q : BitVec 40) (c : BitVec 64) (m : BitVec 128) :
    tagOf (odigQueryN i q c m) = 5 := by
  unfold tagOf odigQueryN oneBlock
  simp only [BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by simp), Nat.shiftLeft_eq]
  simp

theorem tagOf_mdigQuery (c : BitVec 56) (r : BitVec 128) (m : Message) :
    tagOf (mdigQuery c r m) = 14 := by
  unfold tagOf mdigQuery oneBlock
  simp only [BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by simp), Nat.shiftLeft_eq]
  simp

/-- A search's inputs are in its own class: MDIG (tag 14) for a message, ODIG (tag 5) for a key. -/
theorem searchInput_tag (hash : Hash) (sk : SecretKey) (s : SearchId) (ctr : ℕ) :
    tagOf (searchInput hash sk s ctr) = match s with | .inl _ => 14 | .inr _ => 5 := by
  cases s with
  | inl msg => exact tagOf_mdigQuery _ _ _
  | inr key => exact tagOf_odigQuery _ _ _ _

theorem IsLayerDigestQuery.tag {x : Query} (h : IsLayerDigestQuery x) : tagOf x = 5 := by
  obtain ⟨key, c, m, rfl⟩ := h
  exact tagOf_odigQuery _ _ _ _

/-- **Locality** (`SearchFacts.layerMessage_local`). -/
theorem layerMessage_local' (hash hash' : Hash) (sk : SecretKey) (key : LayerKey)
    (h : ∀ q, ¬ IsLayerDigestQuery q → hash q = hash' q) :
    Skeleton.layerMessage hash sk key = Skeleton.layerMessage hash' sk key :=
  layerMessage_local frozen hash hash' sk _ _ fun x hx =>
    h x fun hd => hx.1 (IsLayerDigestQuery.tag hd)

/-- The signer's digest input is the skeleton's `searchInput`. -/
theorem digestInput_eq (hash : Hash) (sk : SecretKey) (msg : Message) (ctr : ℕ) :
    digestInput (randomizer hash sk msg) msg ctr = searchInput hash sk (.inl msg) ctr := rfl

/-- The signer's layer input is the skeleton's `searchInput` (when the message is the honest one). -/
theorem layerInput_eq (hash : Hash) (sk : SecretKey) (key : LayerKey) (ctr : ℕ) :
    layerInput key.1.val key.2.val (layerMessageF hash sk key.1.val key.2.val) ctr =
      searchInput hash sk (.inr key) ctr := rfl

/-! ### The search loop -/

section SearchLoop

variable (hash : Hash)

/-- What the signer's search loop does under one hash function: it fails after `fuel` one-block tries
with no accepted answer, or it stops at the first accepted try `ctr + k`. -/
theorem search_cases {α : Type} (inp : ℕ → Query) (acc : BitVec 256 → Option α)
    (hb : ∀ c, (inp c).blocks = 1) : ∀ (fuel ctr : ℕ),
    (eval hash (search inp acc ctr fuel) = none ∧ blocks hash (search inp acc ctr fuel) = fuel ∧
        ∀ k < fuel, acc (hash (inp (ctr + k))) = none) ∨
      (∃ k < fuel, ∃ x, eval hash (search inp acc ctr fuel) = some (ctr + k, x) ∧
        acc (hash (inp (ctr + k))) = some x ∧ blocks hash (search inp acc ctr fuel) = k + 1 ∧
        ∀ k' < k, acc (hash (inp (ctr + k'))) = none) := by
  intro fuel
  induction fuel with
  | zero => intro ctr; left; simp [search]
  | succ fuel ih =>
    intro ctr
    have hbl : ∀ k : BitVec 256 → Prog (Option (ℕ × α)),
        blocks hash (ask (inp ctr) >>= k) = 1 + blocks hash (k (hash (inp ctr))) := by
      intro k; simp [blocks, hb]
    simp only [search]
    rcases hacc : acc (hash (inp ctr)) with _ | x
    · rcases ih (ctr + 1) with ⟨h1, h2, h3⟩ | ⟨k, hk, x, h1, h2, h3, h4⟩
      · left
        refine ⟨?_, ?_, ?_⟩
        · rw [eval_ask_bind, hacc]; exact h1
        · rw [hbl, hacc]; simp only; omega
        · intro k hk
          rcases k with _ | k
          · simpa using hacc
          · have := h3 k (by omega); rwa [show ctr + 1 + k = ctr + (k + 1) by omega] at this
      · right
        refine ⟨k + 1, by omega, x, ?_, ?_, ?_, ?_⟩
        · rw [eval_ask_bind, hacc]; simp only; rw [h1, show ctr + 1 + k = ctr + (k + 1) by omega]
        · rw [show ctr + (k + 1) = ctr + 1 + k by omega]; exact h2
        · rw [hbl, hacc]; simp only; omega
        · intro k' hk'
          rcases k' with _ | k'
          · simpa using hacc
          · have := h4 k' (by omega); rwa [show ctr + 1 + k' = ctr + (k' + 1) by omega] at this
    · right
      refine ⟨0, by omega, x, ?_, by simpa using hacc, ?_, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
      · rw [eval_ask_bind, hacc]; simp
      · rw [hbl, hacc]; simp

theorem searchInput_blocks (sk : SecretKey) (s : SearchId) (c : ℕ) :
    (searchInput hash sk s c).blocks = 1 := by
  cases s <;> rfl

open Skeleton (SearchSucceeds TryAccepted acceptedCounter tries Accepts) in
/-- The signer's search on the skeleton's inputs, with an acceptance test that agrees with `Accepts`:
its value is the skeleton's accepted counter and its compressions are the skeleton's `tries`. -/
theorem search_skeleton {α : Type} (sk : SecretKey) (s : SearchId) (acc : BitVec 256 → Option α)
    (hacc : ∀ a, (acc a).isSome ↔ Accepts s a) :
    blocks hash (search (searchInput hash sk s) acc 0 (cutoff s)) = tries hash sk s ∧
      (eval hash (search (searchInput hash sk s) acc 0 (cutoff s)) = none ↔ ¬ SearchSucceeds hash sk s) ∧
      ∀ c x, eval hash (search (searchInput hash sk s) acc 0 (cutoff s)) = some (c, x) →
        acceptedCounter hash sk s = some c ∧ acc (hash (searchInput hash sk s c)) = some x := by
  classical
  rcases search_cases hash _ acc (searchInput_blocks hash sk s) (cutoff s) 0 with
    ⟨h1, h2, h3⟩ | ⟨k, hk, x, h1, h2, h3, h4⟩
  · have hns : ¬ SearchSucceeds hash sk s := by
      rintro ⟨c, hc, ha⟩
      have := h3 c hc
      rw [Nat.zero_add] at this
      have := (hacc _).mpr ha
      simp_all
    refine ⟨?_, ?_, ?_⟩
    · rw [h2]; unfold tries acceptedCounter; rw [dif_neg hns]
    · simp [h1, hns]
    · intro c x h; simp [h1] at h
  · rw [Nat.zero_add] at h1 h2
    have htry : TryAccepted hash sk s k := ⟨hk, (hacc _).mp (by rw [h2]; rfl)⟩
    have hss : SearchSucceeds hash sk s := ⟨k, htry⟩
    have hss' : ∃ n, TryAccepted hash sk s n := hss
    have hfind : Nat.find hss' = k := by
      rw [Nat.find_eq_iff]
      refine ⟨htry, fun n hn ⟨_, ha⟩ => ?_⟩
      have := h4 n hn
      rw [Nat.zero_add] at this
      have := (hacc _).mpr ha
      simp_all
    have hac : acceptedCounter hash sk s = some k := by
      unfold acceptedCounter; rw [dif_pos hss]; exact congrArg some hfind
    refine ⟨?_, ?_, ?_⟩
    · rw [h3]; unfold tries; rw [hac]
    · simp [h1, hss]
    · intro c y h
      rw [h1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hac, h2⟩

end SearchLoop

/-! ### Acceptance tests of the frozen set agree with the skeleton's -/

theorem list_sum_range_map (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ c ∈ Finset.range n, f c := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem digitsOf_replicate (r : ℕ) : ∀ (n x : ℕ),
    digitsOfRadices (List.replicate n r) x = ((List.range n).map fun c => x / r ^ c % r, x / r ^ n) := by
  intro n
  induction n with
  | zero => intro x; simp [digitsOfRadices]
  | succ n ih =>
    intro x
    rw [List.replicate_succ, digitsOfRadices, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, pow_zero, Nat.div_one,
      Nat.div_div_eq_div_mul, pow_succ']

theorem decodeDigits_ofLayer_isSome (L : Skeleton.Layer) (hr : 0 < L.radix) (hs : L.split ≤ L.chains)
    (a : BitVec 256) : (decodeDigits (ofLayer L) a).isSome ↔ Skeleton.LayerAccept L a := by
  have hlo : (a.extractLsb' 0 64).toNat % 2 ^ 64 = Skeleton.lowWord a :=
    Nat.mod_eq_of_lt (BitVec.isLt _)
  have hhi : (a.extractLsb' 64 64).toNat % 2 ^ 64 = Skeleton.highWord a :=
    Nat.mod_eq_of_lt (BitVec.isLt _)
  unfold decodeDigits
  simp only [ofLayer, hlo, hhi, List.take_replicate, List.drop_replicate,
    Nat.min_eq_left hs, digitsOf_replicate]
  unfold Skeleton.LayerAccept
  have hpos : ∀ k, 0 < L.radix ^ k := fun k => pow_pos hr k
  have hsum : ((List.range L.split).map (fun c => Skeleton.lowWord a / L.radix ^ c % L.radix) ++
      (List.range (L.chains - L.split)).map (fun c => Skeleton.highWord a / L.radix ^ c % L.radix)).sum =
      ∑ c ∈ Finset.range L.chains, Skeleton.layerDigit L a c := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hs
    simp only [hm, Nat.add_sub_cancel_left]
    rw [List.sum_append, list_sum_range_map, list_sum_range_map, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro c hc
      simp only [Finset.mem_range] at hc
      simp [Skeleton.layerDigit, hc]
    · apply Finset.sum_congr rfl
      intro c _
      simp [Skeleton.layerDigit]
  split
  · rename_i h
    simp only [Option.isSome_some, true_iff]
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · exact (Nat.div_eq_zero_iff_lt (hpos _)).mp h1
    · exact (Nat.div_eq_zero_iff_lt (hpos _)).mp h2
    · rw [← hsum]; exact h3
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨(Nat.div_eq_zero_iff_lt (hpos _)).mpr h1, (Nat.div_eq_zero_iff_lt (hpos _)).mpr h2,
      by rw [hsum]; exact h3⟩

theorem frozen_layer_ok (i : Fin Skeleton.LAYERS) :
    0 < (Skeleton.layer i).radix ∧ (Skeleton.layer i).split ≤ (Skeleton.layer i).chains := by
  revert i; decide

/-- The frozen layer decode accepts exactly the skeleton's `LayerAccept`. -/
theorem frozen_decode_isSome (i : Fin Skeleton.LAYERS) (a : BitVec 256) :
    (decodeDigits (frozen.layer i) a).isSome ↔ Skeleton.LayerAccept (Skeleton.layer i) a := by
  rw [frozen_layer]
  exact decodeDigits_ofLayer_isSome _ (frozen_layer_ok i).1 (frozen_layer_ok i).2 a

theorem frozen_rankOff (t : ℕ) : frozen.rankOff t = Skeleton.rankOffset t := by
  unfold Gen.rankOff Gen.childOff Skeleton.rankOffset Skeleton.childIndexOffset
  rw [frozen_Htot, frozen_rb]; rfl

theorem frozen_childOff (t : ℕ) : frozen.childOff t = Skeleton.childIndexOffset t := by
  unfold Gen.childOff Skeleton.childIndexOffset
  rw [frozen_Htot, frozen_rb]; rfl

/-- The frozen digest parser accepts exactly the skeleton's `Admissible` digests. -/
theorem frozen_parseDigest_isSome (d : BitVec 256) :
    (frozen.parseDigest d).isSome ↔ Skeleton.Admissible d := by
  unfold Gen.parseDigest Skeleton.Admissible Skeleton.digestGate Skeleton.digestRank Gen.field
  simp only [BitVec.extractLsb'_toNat]
  simp only [frozen_rankOff, frozen_Htot, frozen_rb, frozen_ncode.2.2.2]
  have hk : frozen.kt = Skeleton.FOREST_TREES := rfl
  have hg : frozen.gateBits = Skeleton.GATE_BITS := rfl
  have ht : frozen.tau = Skeleton.GATE_THRESHOLD := rfl
  rw [hk, hg, ht]
  split
  · rename_i h
    simp only [Option.isSome_some, true_iff]
    exact ⟨h.1, fun t => h.2 t.val (List.mem_range.mpr t.isLt)⟩
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2⟩
    exact h ⟨h1, fun t ht => h2 ⟨t, List.mem_range.mp ht⟩⟩

theorem frozen_parseDigest_idx (d : BitVec 256) (f : Gen.DigestFields) (h : frozen.parseDigest d = some f) :
    f.idx = (Skeleton.digestIndex d).toNat := by
  unfold Gen.parseDigest at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [Gen.field, Skeleton.digestIndex]
    rw [frozen_Htot]; rfl
  · simp at h

end ShrincsGolfCandidate.BigRung.Spec

#print axioms ShrincsGolfCandidate.BigRung.Spec.counter_injective
#print axioms ShrincsGolfCandidate.BigRung.Spec.layerMessage_local'
