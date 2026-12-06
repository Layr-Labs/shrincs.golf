import ShrincsGolfCandidate.Cubic3S.Security.Sim.Patch

/-!
# Cubic3S Track S3: Finite Domains, `FullSecrets`, & `fullOverlay` (`Sim/Overlay.lean`)

Port of `Bgs4/Ext2899/BlindGame2899/Overlay.lean` onto `Cubic3S`:
- `siteAncestors`, `domWots`, `domMsg`, `domSite`, `domSeed`, `listWots`, `listMsg`, `listSeed`, `listSite`
- `FullSecrets`, `sampleFullSecretsForSk`, `sampleFullSecrets`
- `fullOverlay` (layers: `PRF_msg`, merged-input `H_wots` search prefix, `circuitOverlay`; `H_msg` from `base`)
- `fullOverlay_agrees` (`AgreesOnCircuit`), `fullOverlay_of_prfMsgFrameSk`, `fullOverlay_of_hMsgFrame`,
  `fullOverlay_of_wotsFrame`, `fullOverlay_wirePrfMsg`, `fullOverlay_wireHMsg`, `fullOverlay_wireHWots`
- `circuitOverlay_eq_prfFrameSk` (clean bridge to `prfFrameSk` for 4-layer peeling in `OverlayLaw.lean`)
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Lib.FiniteTable
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- Low 128 bits of `sk` (definitionally equal to `Scheme.skSeedOf`). -/
abbrev skSeed (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128

/-- High 128 bits of `sk` (definitionally equal to `Scheme.skPrfOf`). -/
abbrev skPrf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-! ### 1. Finite Domain Extraction & Topological Lists -/

/-- All ancestor sites of `s` (including `s` itself), defined by well-founded recursion on `labelDepth`. -/
noncomputable def siteAncestors (s : Site) : Finset Site := by
  classical
  exact insert s (((parents s).filterMap Sum.getRight?).toFinset.biUnion fun p =>
    if h : labelDepth (.inr p) < labelDepth (.inr s) then siteAncestors p else ∅)
termination_by labelDepth (.inr s)

theorem mem_siteAncestors_self (s : Site) : s ∈ siteAncestors s := by
  classical
  rw [siteAncestors]
  exact Finset.mem_insert_self _ _

theorem mem_siteAncestors_of_parent {s p : Site} (hp : Sum.inr p ∈ parents s)
    {t : Site} (ht : t ∈ siteAncestors p) : t ∈ siteAncestors s := by
  classical
  rw [siteAncestors]
  apply Finset.mem_insert_of_mem
  rw [Finset.mem_biUnion]
  refine ⟨p, ?_, ?_⟩
  · rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨Sum.inr p, hp, rfl⟩
  · have hlt : labelDepth (.inr p) < labelDepth (.inr s) := labelDepth_parent_lt s hp
    rw [dif_pos hlt]
    exact ht

/-- Finite active WOTS leaf set extracted from a query footprint `D`. -/
noncomputable def domWots (D : Finset Query) : Finset WotsLeaf := by
  classical
  exact D.biUnion fun q => match wotsFrame q with
    | some (w, _, _, _) => if wotsActive w then {w} else ∅
    | none => ∅

/-- Finite message set extracted from a query footprint `D`. -/
noncomputable def domMsg (D : Finset Query) : Finset Message := by
  classical
  exact D.biUnion fun q =>
    (if queryTag q = TAG_PRF_MSG then {extractMsg36 q} else ∅) ∪
    (match hMsgFrame q with | some (_, msg) => {msg} | none => ∅)

/-- Finite downward-closed site set extracted from a query footprint `D`. -/
noncomputable def domSite (D : Finset Query) : Finset Site := by
  classical
  let s0 : Finset Site :=
    insert topRootSite
      ((D.biUnion fun q => match frame q with | some (s, _) => {s} | none => ∅) ∪
       (domWots D).biUnion fun w => (honestMsgChildSites w).toFinset)
  exact s0.biUnion siteAncestors

/-- Finite seed set extracted from a query footprint `D` and `domSite D`. -/
noncomputable def domSeed (D : Finset Query) : Finset Seed := by
  classical
  exact (D.biUnion fun q => (prfSeedsOfQuery q).toFinset) ∪
    ((domSite D).biUnion fun s => ((parents s).filterMap Sum.getLeft?).toFinset)

theorem mem_domWots_of_wotsFrame {D : Finset Query} {q : Query} {w : WotsLeaf} {c : Nat} {lt rt : Node}
    (hq : q ∈ D) (hf : wotsFrame q = some (w, c, lt, rt)) (ha : wotsActive w) : w ∈ domWots D := by
  classical
  unfold domWots
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, by simp [hf, ha]⟩

theorem wotsActive_of_mem_domWots {D : Finset Query} {w : WotsLeaf} (hw : w ∈ domWots D) : wotsActive w := by
  classical
  unfold domWots at hw
  rw [Finset.mem_biUnion] at hw
  obtain ⟨q, _, hq⟩ := hw
  cases hwf : wotsFrame q with
  | none => rw [hwf] at hq; simp at hq
  | some p =>
    rcases p with ⟨w', _, _, _⟩
    rw [hwf] at hq; dsimp only at hq
    split_ifs at hq with ha
    · rw [Finset.mem_singleton.mp hq]; exact ha
    · simp at hq

theorem mem_domMsg_of_prfMsgFrameSk {D : Finset Query} {skp : BitVec 128} {q : Query} {msg : Message}
    (hq : q ∈ D) (hf : prfMsgFrameSk skp q = some msg) : msg ∈ domMsg D := by
  classical
  unfold domMsg
  rw [Finset.mem_biUnion]
  have htag := (queryTag_of_prfMsgFrameSk hf).1
  have hex := (queryTag_of_prfMsgFrameSk hf).2.2
  exact ⟨q, hq, Finset.mem_union_left _ (by simp [htag, hex])⟩

theorem mem_domMsg_of_hMsgFrame {D : Finset Query} {q : Query} {r : RVal} {msg : Message}
    (hq : q ∈ D) (hf : hMsgFrame q = some (r, msg)) : msg ∈ domMsg D := by
  classical
  unfold domMsg
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, Finset.mem_union_right _ (by simp [hf])⟩

theorem mem_domSite_topRootSite (D : Finset Query) : topRootSite ∈ domSite D := by
  classical
  unfold domSite
  rw [Finset.mem_biUnion]
  exact ⟨topRootSite, Finset.mem_insert_self _ _, mem_siteAncestors_self _⟩

theorem mem_domSite_of_frame {D : Finset Query} {q : Query} {s : Site} {xs : List Node}
    (hq : q ∈ D) (hf : frame q = some (s, xs)) : s ∈ domSite D := by
  classical
  unfold domSite
  rw [Finset.mem_biUnion]
  refine ⟨s, Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_), mem_siteAncestors_self _⟩
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, by simp [hf]⟩

theorem mem_domSite_honestMsgChildSites {D : Finset Query} {w : WotsLeaf} (hw : w ∈ domWots D)
    {s : Site} (hs : s ∈ honestMsgChildSites w) : s ∈ domSite D := by
  classical
  unfold domSite
  rw [Finset.mem_biUnion]
  refine ⟨s, Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_), mem_siteAncestors_self _⟩
  rw [Finset.mem_biUnion]
  exact ⟨w, hw, List.mem_toFinset.mpr hs⟩

theorem mem_domSite_of_parent {D : Finset Query} {s p : Site}
    (hs : s ∈ domSite D) (hp : Sum.inr p ∈ parents s) : p ∈ domSite D := by
  classical
  unfold domSite at hs ⊢
  rw [Finset.mem_biUnion] at hs ⊢
  obtain ⟨r, hr, hsr⟩ := hs
  have htrans : ∀ (a b c : Site), b ∈ siteAncestors a → c ∈ siteAncestors b → c ∈ siteAncestors a := by
    intro a
    induction hn : labelDepth (.inr a) using Nat.strongRecOn generalizing a with
    | ind n ih =>
      intro b c hba hcb
      rw [siteAncestors] at hba
      rcases Finset.mem_insert.mp hba with rfl | hbu
      · exact hcb
      · rw [Finset.mem_biUnion] at hbu
        obtain ⟨u, hu, hbu'⟩ := hbu
        rw [List.mem_toFinset, List.mem_filterMap] at hu
        obtain ⟨lbl, hlbl, hget⟩ := hu
        cases lbl with
        | inl _ => cases hget
        | inr u' =>
          simp only [Sum.getRight?, Option.some.injEq] at hget
          subst u'
          have hlt : labelDepth (.inr u) < labelDepth (.inr a) := labelDepth_parent_lt a hlbl
          rw [dif_pos hlt] at hbu'
          have hcu : c ∈ siteAncestors u := ih (labelDepth (.inr u)) (hn ▸ hlt) u rfl b c hbu' hcb
          exact mem_siteAncestors_of_parent hlbl hcu
  exact ⟨r, hr, htrans r s p hsr (mem_siteAncestors_of_parent hp (mem_siteAncestors_self p))⟩

theorem mem_domSeed_of_prfFrameSk {D : Finset Query} {sks : BitVec 128} {q : Query}
    {s0 : Seed} {os1 : Option Seed} (hq : q ∈ D) (hf : prfFrameSk sks q = some (s0, os1)) :
    s0 ∈ domSeed D ∧ ∀ s1, os1 = some s1 → s1 ∈ domSeed D := by
  classical
  obtain ⟨h0, h1⟩ := prfSeedsOfQuery_mem_of_prfFrameSk hf
  unfold domSeed
  refine ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hq, List.mem_toFinset.mpr h0⟩),
    fun s1 hs1 => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hq, List.mem_toFinset.mpr (h1 s1 hs1)⟩)⟩

theorem mem_domSeed_of_parent {D : Finset Query} {s : Site} {seed : Seed}
    (hs : s ∈ domSite D) (hp : Sum.inl seed ∈ parents s) : seed ∈ domSeed D := by
  classical
  unfold domSeed
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩)
  rw [List.mem_toFinset, List.mem_filterMap]
  exact ⟨Sum.inl seed, hp, rfl⟩

/-- `Nodup` list orderings extracted from `D` (`listSite D` sorted by decreasing `labelDepth`). -/
noncomputable def listWots (D : Finset Query) : List WotsLeaf := (domWots D).toList
noncomputable def listMsg (D : Finset Query) : List Message := (domMsg D).toList
noncomputable def listSeed (D : Finset Query) : List Seed := (domSeed D).toList
noncomputable def listSite (D : Finset Query) : List Site :=
  (domSite D).toList.mergeSort (fun s1 s2 => decide (labelDepth (.inr s2) ≤ labelDepth (.inr s1)))

theorem listWots_nodup (D : Finset Query) : (listWots D).Nodup := Finset.nodup_toList _
theorem listMsg_nodup (D : Finset Query) : (listMsg D).Nodup := Finset.nodup_toList _
theorem listSeed_nodup (D : Finset Query) : (listSeed D).Nodup := Finset.nodup_toList _

theorem listSite_perm (D : Finset Query) : (listSite D).Perm (domSite D).toList :=
  List.mergeSort_perm _ _

theorem listSite_nodup (D : Finset Query) : (listSite D).Nodup :=
  (listSite_perm D).nodup_iff.mpr (Finset.nodup_toList _)

theorem mem_listWots (D : Finset Query) (w : WotsLeaf) : w ∈ listWots D ↔ w ∈ domWots D :=
  Finset.mem_toList
theorem mem_listMsg (D : Finset Query) (m : Message) : m ∈ listMsg D ↔ m ∈ domMsg D :=
  Finset.mem_toList
theorem mem_listSeed (D : Finset Query) (s : Seed) : s ∈ listSeed D ↔ s ∈ domSeed D :=
  Finset.mem_toList
theorem mem_listSite (D : Finset Query) (s : Site) : s ∈ listSite D ↔ s ∈ domSite D := by
  rw [(listSite_perm D).mem_iff, Finset.mem_toList]

theorem listSite_pairwise (D : Finset Query) :
    (listSite D).Pairwise (fun s1 s2 => labelDepth (.inr s2) ≤ labelDepth (.inr s1)) := by
  have hpw := List.pairwise_mergeSort
    (le := fun s1 s2 : Site => decide (labelDepth (.inr s2) ≤ labelDepth (.inr s1)))
    (l := (domSite D).toList)
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega)
  exact hpw.imp fun h => of_decide_eq_true h

/-! ### 2. `FullSecrets` & `fullOverlay` -/

/-- All eagerly planted secret values (symbolic in `mFts`, `mWots`). `H_msg` is NOT planted. -/
structure FullSecrets (mFts mWots : Nat) where
  sk : SecretKey
  v : CircuitVals
  prfMsg : Message → BitVec 256
  wotsRaw : WotsLeaf → Fin mWots → BitVec 256

/-- Sample all eager secret tables on the finite domain lists of `D` for a fixed `sk`. -/
noncomputable def sampleFullSecretsForSk (mFts mWots : Nat) (D : Finset Query) (sk : SecretKey) :
    ProbComp (FullSecrets mFts mWots) := do
  let sv ← sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let av ← sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let prfMsg ← sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
  return { sk, v := ⟨sv, av⟩, prfMsg, wotsRaw }

/-- Sample `sk ← $ᵗ SecretKey` together with all eager secret tables on `D`. -/
noncomputable def sampleFullSecrets (mFts mWots : Nat) (D : Finset Query) :
    ProbComp (FullSecrets mFts mWots) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  sampleFullSecretsForSk mFts mWots D sk

@[simp] theorem probFailure_sampleFullSecretsForSk (mFts mWots : Nat) (D : Finset Query) (sk : SecretKey) :
    Pr[⊥ | sampleFullSecretsForSk mFts mWots D sk] = 0 := by
  simp [sampleFullSecretsForSk]

@[simp] theorem probFailure_sampleFullSecrets (mFts mWots : Nat) (D : Finset Query) :
    Pr[⊥ | sampleFullSecrets mFts mWots D] = 0 := by
  simp [sampleFullSecrets]

/-- Bridge expressing `circuitOverlay` directly in terms of `prfFrameSk`. -/
theorem circuitOverlay_eq_prfFrameSk (base : Hash) (sks : BitVec 128) (v : CircuitVals) (q : Query) :
    circuitOverlay base sks v q =
      match prfFrameSk sks q with
      | some (s0, some s1) => packPrfPair (v.sv s0) (v.sv s1)
      | some (s0, none) => packPrfPair (v.sv s0) ((base q).extractLsb' 128 128)
      | none =>
          match frame q with
          | some (s, xs) => if xs = (parents s).map (labelNode v) then v.av s else base q
          | none => base q := by
  unfold circuitOverlay prfFrameSk
  cases hp : prfFrame q with
  | none => rfl
  | some p =>
    rcases p with ⟨a, sk⟩
    dsimp only
    by_cases hsk : sk = sks
    · subst hsk
      rw [if_pos rfl, if_pos rfl]
      have hq : q = prfQuery a sk := query_eq_prfQuery_of_prfFrame hp
      cases a with
      | fts pos who pair =>
        simp [prfVal, prfAddrSeeds]
      | ht l tree leaf pair =>
        have h0 : 2 * pair.val < htL l.val := by have := pair.isLt; omega
        unfold prfVal prfAddrSeeds
        dsimp only
        by_cases h1 : 2 * pair.val + 1 < htL l.val
        · simp [h0, h1]
        · simp only [h0, h1, ↓reduceDIte]
          rw [← hq]
    · rw [if_neg hsk, if_neg hsk]
      rw [frame_eq_none_of_prfFrame hp]

/-- Full overlay of `ω : FullSecrets mFts mWots` on top of an arbitrary base hash function `base`. -/
noncomputable def fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (q : Query) :
    BitVec 256 := by
  classical
  exact
    match prfMsgFrameSk (skPrf ω.sk) q with
    | some msg => ω.prfMsg msg
    | none =>
      match wotsFrame q with
      | some (w, c, lt, rt) =>
          if h : wotsActive w ∧ (lt, rt) = honestMsgChild ω.v w ∧
              inSearchPrefix (decodeHWots w.l.val) (htSearchCap mWots w.l.val)
                (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
            ω.wotsRaw w ⟨c, lt_of_lt_of_le h.2.2.1 (htSearchCap_le mWots w.l.val)⟩
          else base q
      | none => circuitOverlay base (skSeed ω.sk) ω.v q

theorem fullOverlay_eq_circuitOverlay_of_prfFrame {mFts mWots : Nat} (base : Hash)
    (ω : FullSecrets mFts mWots) {q : Query} {p : PrfAddr × BitVec 128}
    (hp : prfFrame q = some p) :
    fullOverlay base ω q = circuitOverlay base (skSeed ω.sk) ω.v q := by
  unfold fullOverlay
  rw [prfMsgFrameSk_eq_none_of_prfFrame hp, wotsFrame_eq_none_of_prfFrame hp]

theorem fullOverlay_eq_circuitOverlay_of_frame {mFts mWots : Nat} (base : Hash)
    (ω : FullSecrets mFts mWots) {q : Query} {p : Site × List Node}
    (hf : frame q = some p) :
    fullOverlay base ω q = circuitOverlay base (skSeed ω.sk) ω.v q := by
  unfold fullOverlay
  rw [prfMsgFrameSk_eq_none_of_frame hf, wotsFrame_eq_none_of_frame hf]

theorem fullOverlay_agrees {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) :
    AgreesOnCircuit (fullOverlay base ω) (skSeed ω.sk) ω.v := by
  have hag := circuitOverlay_agrees base (skSeed ω.sk) ω.v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pos who pair
    rw [fullOverlay_eq_circuitOverlay_of_prfFrame base ω (prfFrame_prfQuery (.fts pos who pair) (skSeed ω.sk))]
    exact hag.prfFts pos who pair
  · intro l tree leaf pair h0
    rw [fullOverlay_eq_circuitOverlay_of_prfFrame base ω (prfFrame_prfQuery (.ht l tree leaf pair) (skSeed ω.sk))]
    exact hag.prfHtLo l tree leaf pair h0
  · intro l tree leaf pair h1
    rw [fullOverlay_eq_circuitOverlay_of_prfFrame base ω (prfFrame_prfQuery (.ht l tree leaf pair) (skSeed ω.sk))]
    exact hag.prfHtHi l tree leaf pair h1
  · intro s
    rw [fullOverlay_eq_circuitOverlay_of_frame base ω (frame_canonicalQuery ω.v s)]
    exact hag.site s

theorem fullOverlay_of_prfMsgFrameSk {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {msg : Message} (h : prfMsgFrameSk (skPrf ω.sk) q = some msg) :
    fullOverlay base ω q = ω.prfMsg msg := by
  unfold fullOverlay; rw [h]

/-- `H_msg` is never planted: `fullOverlay` answers every `H_msg` query from `base`. -/
theorem fullOverlay_of_hMsgFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {res : RVal × Message} (h : hMsgFrame q = some res) :
    fullOverlay base ω q = base q := by
  unfold fullOverlay
  rw [prfMsgFrameSk_eq_none_of_hMsgFrame h, wotsFrame_eq_none_of_hMsgFrame h]
  unfold circuitOverlay
  rw [prfFrame_eq_none_of_hMsgFrame h, frame_eq_none_of_hMsgFrame h]

theorem fullOverlay_of_wotsFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {w : WotsLeaf} {c : Nat} {lt rt : Node} (h : wotsFrame q = some (w, c, lt, rt)) :
    fullOverlay base ω q =
      letI := Classical.propDecidable
      if hc : wotsActive w ∧ (lt, rt) = honestMsgChild ω.v w ∧
          inSearchPrefix (decodeHWots w.l.val) (htSearchCap mWots w.l.val)
            (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
        ω.wotsRaw w ⟨c, lt_of_lt_of_le hc.2.2.1 (htSearchCap_le mWots w.l.val)⟩
      else base q := by
  unfold fullOverlay
  rw [prfMsgFrameSk_eq_none_of_wotsFrame h, h]; dsimp only
  by_cases hc : wotsActive w ∧ (lt, rt) = honestMsgChild ω.v w ∧
      inSearchPrefix (decodeHWots w.l.val) (htSearchCap mWots w.l.val)
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c
  · rw [dif_pos hc, dif_pos hc]
  · rw [dif_neg hc, dif_neg hc]

theorem fullOverlay_wirePrfMsg {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) :
    fullOverlay base ω (wirePrfMsg (skPrf ω.sk) msg) = ω.prfMsg msg :=
  fullOverlay_of_prfMsgFrameSk base ω (prfMsgFrameSk_wirePrfMsg (skPrf ω.sk) msg)

theorem fullOverlay_wireHMsg {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (r : RVal) (msg : Message) :
    fullOverlay base ω (wireHMsg r msg) = base (wireHMsg r msg) :=
  fullOverlay_of_hMsgFrame base ω (hMsgFrame_wireHMsg r msg)

theorem fullOverlay_wireHWots {mFts mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (base : Hash) (ω : FullSecrets mFts mWots) (w : WotsLeaf) (ha : wotsActive w)
    (c : Fin (htSearchCap mWots w.l.val))
    (hc : inSearchPrefix (decodeHWots w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c.val) :
    fullOverlay base ω (wireHWots w.l.val w.tree.val w.leaf.val c.val (honestMsgChild ω.v w).1
        (honestMsgChild ω.v w).2) =
      ω.wotsRaw w ⟨c.val, lt_of_lt_of_le c.isLt (htSearchCap_le mWots w.l.val)⟩ := by
  have hc24 : c.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le c.isLt (htSearchCap_le mWots w.l.val)) hmWots
  have hf := wotsFrame_wireHWots w c.val hc24 (honestMsgChild ω.v w).1 (honestMsgChild ω.v w).2
  rw [fullOverlay_of_wotsFrame base ω hf, dif_pos ⟨ha, rfl, hc⟩]

end ShrincsGolfCandidate.Cubic3S.Security.Sim
