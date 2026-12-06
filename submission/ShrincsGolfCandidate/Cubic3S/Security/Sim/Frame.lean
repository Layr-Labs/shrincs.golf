import ShrincsGolfCandidate.Cubic3S.Security.Circuit

/-!
# Cubic3S Track S3: Query Framing Helpers, Secret Extraction, & Circuit DAG Depth (`Sim/Frame.lean`)

Port of `Bgs4/Ext2899/BlindGame2899/Frame.lean` onto `Cubic3S`'s frozen `C2+` core (`S = 2,851 B`)
and Track S1's `Circuit.lean`:
- `M_WOTS = 2^23`, `htSearchCap`, `htSearchCap_M_WOTS`
- `extractSkSeed`, `extractSkPrf`, `extractMsg36` for Tags `0, 1, 2, 6`
- `prfMsgFrameSk`, `prfFrameSk`, `prfAddrSeeds`, `prfSeedsOfQuery`, `seedPrfAddr` (disjoint PRF seed pairs)
- Complete pairwise disjointness across the 5 query frames (`frame`, `prfFrame`, `wotsFrame`, `hMsgFrame`, `prfMsgFrame`)
- `labelDepth` and `labelDepth_parent_lt` (strict topological ordering of the `Cubic3S` circuit DAG)
- `honestMsgChildSites` (the 0 or 2 `Site`s feeding `honestMsgChild v w`)
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. WOTS+C Search Caps & Layer Bounds -/

/-- WOTS+C search vector length across `d = 4` HT layers (`2^23`); per-layer caps `htRadix l < 2^21`. -/
def M_WOTS : Nat := 2 ^ 23

/-- Per-layer HT search cap inside `Fin mWots` (`htRadix l` when `mWots = M_WOTS`). -/
def htSearchCap (mWots l : Nat) : Nat := min mWots (htRadix l)

theorem htSearchCap_le (mWots l : Nat) : htSearchCap mWots l ≤ mWots := Nat.min_le_left _ _

theorem htSearchCap_M_WOTS (l : Nat) (hl : l < D_LAYERS) :
    htSearchCap M_WOTS l = htMaxCtr l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem M_WOTS_le_pow24 : M_WOTS ≤ 2 ^ 24 := by decide

theorem M_FTS_lt_pow32 : M_FTS < 2 ^ 32 := by decide

theorem htHeight_le_ten (l : Nat) (hl : l < D_LAYERS) : htHeight l ≤ 10 := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem htTreeBits_le_28 (l : Nat) (hl : l < D_LAYERS) : htTreeBits l ≤ 28 := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

/-- A `WotsLeaf` is active iff at layer `0` its global FTS position `tree * 512 + leaf < HT_INST`
    (so `Circuit.honestMsgChild` refers to two genuine secret circuit sites, never constant `(0, 0)`). -/
def wotsActive (w : WotsLeaf) : Prop :=
  w.l.val = 0 → w.tree.val * 512 + w.leaf.val < HT_INST

instance : DecidablePred wotsActive := fun w => by
  unfold wotsActive; infer_instance

/-- Alias matching Track S4 (`Proj/BlindProjO2*`). -/
abbrev wotsValid : WotsLeaf → Prop := wotsActive

theorem wotsActive_wotsLeafOfPos (l : Fin D_LAYERS) (pos : Fin HT_INST) :
    wotsActive (wotsLeafOfPos l pos) := by
  intro hl0
  change l.val = 0 at hl0
  simp only [wotsLeafOfPos, htTree, htLeaf]
  rw [hl0]
  simp only [htBitOffset, htHeight]
  have hlt := pos.isLt
  omega

/-! ### 2. Word Packing & Secret Extraction -/

/-- Pack two 64-bit little-endian words into a 128-bit bitvector. -/
def pack2Words (w0 w1 : BitVec 64) : BitVec 128 := w1 ++ w0

/-- Pack four 64-bit little-endian words into a 256-bit message. -/
def pack4Words (w0 w1 w2 w3 : BitVec 64) : Message :=
  BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))

theorem pack2Words_extract (x : BitVec 128) :
    pack2Words (bv128Word x 0) (bv128Word x 1) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack2Words, bv128Word, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases hlt : i < 64
  · simp [hlt]
  · simp [hlt, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem pack4Words_extract (m : Message) :
    pack4Words (msgWord m 0) (msgWord m 1) (msgWord m 2) (msgWord m 3) = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack4Words, msgWord, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  by_cases h64 : i < 64
  · simp [h64, show i < 128 by omega]
  · by_cases h128 : i < 128
    · simp [h64, h128, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
    · by_cases h192 : i < 192
      · simp [h128, show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega]
      · simp [h128, show ¬ (i - 128 < 64) by omega, show i - 128 - 64 < 64 by omega,
          show 192 + (i - 128 - 64) = i by omega]

/-- Extract candidate 128-bit `skSeed` from words 2..3 of a `TAG_FTS_PRF` or `TAG_WOTS_PRF` query. -/
def extractSkSeed (q : Query) : BitVec 128 :=
  pack2Words (unpackWord q.2 2) (unpackWord q.2 3)

/-- Extract candidate 128-bit `skPrf` from words 1..2 of a `TAG_PRF_MSG` query. -/
def extractSkPrf (q : Query) : BitVec 128 :=
  pack2Words (unpackWord q.2 1) (unpackWord q.2 2)

/-- Extract candidate 256-bit `Message` from words 3..6 of a `TAG_PRF_MSG` or `TAG_H_MSG` query. -/
def extractMsg36 (q : Query) : Message :=
  pack4Words (unpackWord q.2 3) (unpackWord q.2 4) (unpackWord q.2 5) (unpackWord q.2 6)

@[simp] theorem extractSkSeed_wireFtsPrf (pos who pair : Nat) (skSeed : BitVec 128) :
    extractSkSeed (wireFtsPrf pos who pair skSeed) = skSeed := by
  unfold extractSkSeed wireFtsPrf
  rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
  exact pack2Words_extract skSeed

@[simp] theorem extractSkSeed_wireWotsPrf (l tr lf pair : Nat) (skSeed : BitVec 128) :
    extractSkSeed (wireWotsPrf l tr lf pair skSeed) = skSeed := by
  unfold extractSkSeed wireWotsPrf
  rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
  exact pack2Words_extract skSeed

@[simp] theorem extractSkSeed_prfQuery (a : PrfAddr) (skSeed : BitVec 128) :
    extractSkSeed (prfQuery a skSeed) = skSeed := by
  cases a <;> simp [prfQuery]

@[simp] theorem extractSkPrf_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    extractSkPrf (wirePrfMsg skPrf msg) = skPrf := by
  unfold extractSkPrf wirePrfMsg
  rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
  exact pack2Words_extract skPrf

@[simp] theorem extractMsg36_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    extractMsg36 (wirePrfMsg skPrf msg) = msg := by
  unfold extractMsg36 wirePrfMsg
  rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide),
      query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
  exact pack4Words_extract msg

@[simp] theorem extractMsg36_wireHMsg (r : RVal) (msg : Message) :
    extractMsg36 (wireHMsg r msg) = msg := by
  unfold extractMsg36 wireHMsg
  rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide),
      query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
  exact pack4Words_extract msg

/-! ### 3. Tag Extraction & Pairwise Disjointness of All 5 Query Frames -/

theorem queryTag_of_frame {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s, xs)) :
    queryTag q = TAG_FTS_GUARD ∨ queryTag q = TAG_FTS_NODE ∨
    queryTag q = TAG_FTS_LEAF ∨ queryTag q = TAG_WOTS_CH ∨
    queryTag q = TAG_WOTS_PK ∨ queryTag q = TAG_HT_NODE := by
  rw [query_eq_siteQuery_of_frame hf]
  exact queryTag_of_siteQuery s xs

theorem queryTag_of_prfFrame {q : Query} {a : PrfAddr} {sk : BitVec 128}
    (hf : prfFrame q = some (a, sk)) :
    (queryTag q = TAG_FTS_PRF ∨ queryTag q = TAG_WOTS_PRF) ∧ extractSkSeed q = sk := by
  rw [query_eq_prfQuery_of_prfFrame hf]
  exact ⟨queryTag_of_prfQuery a sk, extractSkSeed_prfQuery a sk⟩

theorem queryTag_of_wotsFrame {q : Query} {res : WotsLeaf × Nat × Node × Node}
    (hf : wotsFrame q = some res) : queryTag q = TAG_H_WOTS := by
  rcases res with ⟨w, c, lt, rt⟩
  rw [(query_eq_wireHWots_of_wotsFrame hf).1]
  exact queryTag_wireHWots _ _ _ _ _ _

theorem queryTag_of_hMsgFrame {q : Query} {res : RVal × Message}
    (hf : hMsgFrame q = some res) : queryTag q = TAG_H_MSG := by
  rcases res with ⟨r, m⟩
  rw [query_eq_wireHMsg_of_hMsgFrame hf]
  exact queryTag_wireHMsg r m

theorem queryTag_of_prfMsgFrame {q : Query} {sk : BitVec 128} {msg : Message}
    (hf : prfMsgFrame q = some (sk, msg)) :
    queryTag q = TAG_PRF_MSG ∧ extractSkPrf q = sk ∧ extractMsg36 q = msg := by
  rw [query_eq_wirePrfMsg_of_prfMsgFrame hf]
  exact ⟨queryTag_wirePrfMsg sk msg, extractSkPrf_wirePrfMsg sk msg, extractMsg36_wirePrfMsg sk msg⟩

/-- Key-filtered `prfMsgFrame` matching `Bgs4`'s `prfMsgFrame skPrf q`. -/
def prfMsgFrameSk (skPrf : BitVec 128) (q : Query) : Option Message :=
  match prfMsgFrame q with
  | some (sk, msg) => if sk = skPrf then some msg else none
  | none => none

theorem prfMsgFrameSk_of_prfMsgFrame {skPrf : BitVec 128} {q : Query} {msg : Message}
    (h : prfMsgFrame q = some (skPrf, msg)) : prfMsgFrameSk skPrf q = some msg := by
  unfold prfMsgFrameSk
  rw [h]; dsimp only; rw [if_pos rfl]

theorem prfMsgFrameSk_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    prfMsgFrameSk skPrf (wirePrfMsg skPrf msg) = some msg :=
  prfMsgFrameSk_of_prfMsgFrame (prfMsgFrame_wirePrfMsg skPrf msg)

theorem wirePrfMsg_of_prfMsgFrameSk {skPrf : BitVec 128} {q : Query} {msg : Message}
    (hf : prfMsgFrameSk skPrf q = some msg) : q = wirePrfMsg skPrf msg := by
  unfold prfMsgFrameSk at hf
  cases h : prfMsgFrame q with
  | none => rw [h] at hf; cases hf
  | some p =>
    rcases p with ⟨sk, m⟩
    rw [h] at hf; dsimp only at hf
    split_ifs at hf with hsk
    · cases hf; subst hsk; exact query_eq_wirePrfMsg_of_prfMsgFrame h

theorem queryTag_of_prfMsgFrameSk {skPrf : BitVec 128} {q : Query} {msg : Message}
    (hf : prfMsgFrameSk skPrf q = some msg) :
    queryTag q = TAG_PRF_MSG ∧ extractSkPrf q = skPrf ∧ extractMsg36 q = msg := by
  rw [wirePrfMsg_of_prfMsgFrameSk hf]
  exact ⟨queryTag_wirePrfMsg skPrf msg, extractSkPrf_wirePrfMsg skPrf msg, extractMsg36_wirePrfMsg skPrf msg⟩

theorem prfFrame_eq_none_of_frame {q : Query} {p : Site × List Node}
    (h : frame q = some p) : prfFrame q = none := by
  cases hp : prfFrame q with
  | none => rfl
  | some r => exact absurd (frame_eq_none_of_prfFrame hp) (by rw [h]; simp)

theorem wotsFrame_eq_none_of_frame {q : Query} {p : Site × List Node}
    (h : frame q = some p) : wotsFrame q = none := by
  cases hw : wotsFrame q with
  | none => rfl
  | some r => exact absurd (frame_eq_none_of_wotsFrame hw) (by rw [h]; simp)

theorem wotsFrame_eq_none_of_prfFrame {q : Query} {p : PrfAddr × BitVec 128}
    (h : prfFrame q = some p) : wotsFrame q = none := by
  cases hw : wotsFrame q with
  | none => rfl
  | some r => exact absurd (prfFrame_eq_none_of_wotsFrame hw) (by rw [h]; simp)

theorem prfMsgFrame_eq_none_of_frame {q : Query} {p : Site × List Node}
    (h : frame q = some p) : prfMsgFrame q = none := by
  cases hm : prfMsgFrame q with
  | none => rfl
  | some r =>
    exfalso
    have ht1 := (queryTag_of_prfMsgFrame hm).1
    have ht2 := queryTag_of_frame h
    rw [ht1] at ht2
    rcases ht2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
      simp [TAG_PRF_MSG, TAG_FTS_GUARD, TAG_FTS_NODE, TAG_FTS_LEAF,
            TAG_WOTS_CH, TAG_WOTS_PK, TAG_HT_NODE] at h2

theorem prfMsgFrame_eq_none_of_prfFrame {q : Query} {p : PrfAddr × BitVec 128}
    (h : prfFrame q = some p) : prfMsgFrame q = none := by
  cases hm : prfMsgFrame q with
  | none => rfl
  | some r =>
    exfalso
    have ht1 := (queryTag_of_prfMsgFrame hm).1
    have ht2 := (queryTag_of_prfFrame h).1
    rw [ht1] at ht2
    rcases ht2 with h2 | h2 <;> simp [TAG_PRF_MSG, TAG_FTS_PRF, TAG_WOTS_PRF] at h2

theorem prfMsgFrame_eq_none_of_wotsFrame {q : Query} {p : WotsLeaf × Nat × Node × Node}
    (h : wotsFrame q = some p) : prfMsgFrame q = none := by
  cases hm : prfMsgFrame q with
  | none => rfl
  | some r =>
    exfalso
    have ht1 := (queryTag_of_prfMsgFrame hm).1
    have ht2 := queryTag_of_wotsFrame h
    rw [ht1] at ht2; simp [TAG_PRF_MSG, TAG_H_WOTS] at ht2

theorem prfMsgFrame_eq_none_of_hMsgFrame {q : Query} {p : RVal × Message}
    (h : hMsgFrame q = some p) : prfMsgFrame q = none := by
  cases hm : prfMsgFrame q with
  | none => rfl
  | some r =>
    exfalso
    have ht1 := (queryTag_of_prfMsgFrame hm).1
    have ht2 := queryTag_of_hMsgFrame h
    rw [ht1] at ht2; simp [TAG_PRF_MSG, TAG_H_MSG] at ht2

theorem wotsFrame_eq_none_of_hMsgFrame {q : Query} {p : RVal × Message}
    (h : hMsgFrame q = some p) : wotsFrame q = none := by
  cases hw : wotsFrame q with
  | none => rfl
  | some r =>
    exfalso
    have ht1 := queryTag_of_wotsFrame hw
    have ht2 := queryTag_of_hMsgFrame h
    rw [ht1] at ht2; simp [TAG_H_WOTS, TAG_H_MSG] at ht2

theorem prfFrame_eq_none_of_hMsgFrame {q : Query} {p : RVal × Message}
    (h : hMsgFrame q = some p) : prfFrame q = none := by
  cases hp : prfFrame q with
  | none => rfl
  | some r =>
    exfalso
    have ht1 := (queryTag_of_prfFrame hp).1
    have ht2 := queryTag_of_hMsgFrame h
    rw [ht2] at ht1
    rcases ht1 with h1 | h1 <;> simp [TAG_H_MSG, TAG_FTS_PRF, TAG_WOTS_PRF] at h1

theorem prfMsgFrameSk_eq_none_of_frame {skPrf : BitVec 128} {q : Query} {p : Site × List Node}
    (h : frame q = some p) : prfMsgFrameSk skPrf q = none := by
  simp [prfMsgFrameSk, prfMsgFrame_eq_none_of_frame h]

theorem prfMsgFrameSk_eq_none_of_prfFrame {skPrf : BitVec 128} {q : Query} {p : PrfAddr × BitVec 128}
    (h : prfFrame q = some p) : prfMsgFrameSk skPrf q = none := by
  simp [prfMsgFrameSk, prfMsgFrame_eq_none_of_prfFrame h]

theorem prfMsgFrameSk_eq_none_of_wotsFrame {skPrf : BitVec 128} {q : Query} {p : WotsLeaf × Nat × Node × Node}
    (h : wotsFrame q = some p) : prfMsgFrameSk skPrf q = none := by
  simp [prfMsgFrameSk, prfMsgFrame_eq_none_of_wotsFrame h]

theorem prfMsgFrameSk_eq_none_of_hMsgFrame {skPrf : BitVec 128} {q : Query} {p : RVal × Message}
    (h : hMsgFrame q = some p) : prfMsgFrameSk skPrf q = none := by
  simp [prfMsgFrameSk, prfMsgFrame_eq_none_of_hMsgFrame h]

theorem frame_eq_none_of_prfMsgFrameSk {skPrf : BitVec 128} {q : Query} {msg : Message}
    (h : prfMsgFrameSk skPrf q = some msg) : frame q = none := by
  cases hf : frame q with
  | none => rfl
  | some r => exact absurd (prfMsgFrameSk_eq_none_of_frame hf) (by rw [h]; simp)

theorem prfFrame_eq_none_of_prfMsgFrameSk {skPrf : BitVec 128} {q : Query} {msg : Message}
    (h : prfMsgFrameSk skPrf q = some msg) : prfFrame q = none := by
  cases hp : prfFrame q with
  | none => rfl
  | some r => exact absurd (prfMsgFrameSk_eq_none_of_prfFrame hp) (by rw [h]; simp)

theorem wotsFrame_eq_none_of_prfMsgFrameSk {skPrf : BitVec 128} {q : Query} {msg : Message}
    (h : prfMsgFrameSk skPrf q = some msg) : wotsFrame q = none := by
  cases hw : wotsFrame q with
  | none => rfl
  | some r => exact absurd (prfMsgFrameSk_eq_none_of_wotsFrame hw) (by rw [h]; simp)

/-! ### 4. PRF Seed Decomposition & Disjointness (`prfAddrSeeds`, `prfSeedsOfQuery`) -/

/-- The 1 or 2 `Seed`s generated by a `PrfAddr`. -/
def prfAddrSeeds : PrfAddr → Seed × Option Seed
  | .fts pos who pair =>
      (.fts pos who ⟨2 * pair.val, by have := pair.isLt; omega⟩,
       some (.fts pos who ⟨2 * pair.val + 1, by have := pair.isLt; omega⟩))
  | .ht l tree leaf pair =>
      let s0 : Seed := .ht l tree leaf ⟨2 * pair.val, by have := pair.isLt; omega⟩
      if h1 : 2 * pair.val + 1 < htL l.val then
        (s0, some (.ht l tree leaf ⟨2 * pair.val + 1, h1⟩))
      else (s0, none)

/-- List of `Seed`s belonging to a `PrfAddr`. -/
def prfAddrSeedList (a : PrfAddr) : List Seed :=
  match prfAddrSeeds a with
  | (s0, some s1) => [s0, s1]
  | (s0, none) => [s0]

/-- Map every `Seed` back to its unique `PrfAddr`. -/
def seedPrfAddr : Seed → PrfAddr
  | .fts pos who leaf => .fts pos who ⟨leaf.val / 2, by have := leaf.isLt; omega⟩
  | .ht l tree leaf ci => .ht l tree leaf ⟨ci.val / 2, by have := ci.isLt; omega⟩

theorem seedPrfAddr_of_prfAddrSeeds_fst (a : PrfAddr) :
    seedPrfAddr (prfAddrSeeds a).1 = a := by
  cases a with
  | fts pos who pair =>
    simp only [prfAddrSeeds, seedPrfAddr, Nat.mul_div_right _ (by decide : 0 < 2)]
  | ht l tree leaf pair =>
    dsimp only [prfAddrSeeds]
    split_ifs <;> simp only [seedPrfAddr, Nat.mul_div_right _ (by decide : 0 < 2)]

theorem seedPrfAddr_of_prfAddrSeeds_snd {a : PrfAddr} {s1 : Seed}
    (h : (prfAddrSeeds a).2 = some s1) : seedPrfAddr s1 = a := by
  cases a with
  | fts pos who pair =>
    simp only [prfAddrSeeds, Option.some.injEq] at h
    subst h
    simp only [seedPrfAddr]
    congr 1; apply Fin.ext; dsimp only; omega
  | ht l tree leaf pair =>
    dsimp only [prfAddrSeeds] at h
    split_ifs at h with h1
    · injection h with h'; subst h'
      simp only [seedPrfAddr]
      congr 1; apply Fin.ext; dsimp only; omega

theorem prfAddrSeeds_ne {a : PrfAddr} {s1 : Seed}
    (h : (prfAddrSeeds a).2 = some s1) : (prfAddrSeeds a).1 ≠ s1 := by
  cases a with
  | fts pos who pair =>
    simp only [prfAddrSeeds, Option.some.injEq] at h
    subst h
    intro heq; injection heq with _ _ hlf
    have := congrArg Fin.val hlf; dsimp only at this; omega
  | ht l tree leaf pair =>
    dsimp only [prfAddrSeeds] at h
    split_ifs at h with h1
    · injection h with h'; subst h'
      dsimp only [prfAddrSeeds]; rw [dif_pos h1]
      intro heq; injection heq with _ _ _ hci
      have := congrArg Fin.val hci; dsimp only at this; omega

/-- Key-filtered `prfFrame` returning `(Seed × Option Seed)` (matching `Bgs4`'s `prfFrame skSeed q`). -/
def prfFrameSk (skSeed : BitVec 128) (q : Query) : Option (Seed × Option Seed) :=
  match prfFrame q with
  | some (a, sk) => if sk = skSeed then some (prfAddrSeeds a) else none
  | none => none

/-- Exact list of `Seed`s recovered from query `q` without knowing `skSeed`. -/
def prfSeedsOfQuery (q : Query) : List Seed :=
  match prfFrame q with
  | some (a, _) => prfAddrSeedList a
  | none => []

theorem prfSeedsOfQuery_mem_of_prfFrameSk {skSeed : BitVec 128} {q : Query}
    {s0 : Seed} {os1 : Option Seed} (hf : prfFrameSk skSeed q = some (s0, os1)) :
    s0 ∈ prfSeedsOfQuery q ∧ (∀ s1, os1 = some s1 → s1 ∈ prfSeedsOfQuery q) := by
  unfold prfFrameSk at hf
  unfold prfSeedsOfQuery
  cases hp : prfFrame q with
  | none => rw [hp] at hf; cases hf
  | some p =>
    rcases p with ⟨a, sk⟩
    rw [hp] at hf; dsimp only at hf ⊢
    split_ifs at hf with hsk
    · injection hf with hpair
      unfold prfAddrSeedList
      rw [hpair]
      cases os1 with
      | none => exact ⟨by simp, fun _ h => by cases h⟩
      | some s1 => exact ⟨by simp, fun s1' h => by cases h; simp⟩

theorem prfQuery_of_prfFrameSk {skSeed : BitVec 128} {q : Query}
    {s0 : Seed} {os1 : Option Seed} (hf : prfFrameSk skSeed q = some (s0, os1)) :
    q = prfQuery (seedPrfAddr s0) skSeed ∧
      (∀ s1, os1 = some s1 → q = prfQuery (seedPrfAddr s1) skSeed) := by
  unfold prfFrameSk at hf
  cases hp : prfFrame q with
  | none => rw [hp] at hf; cases hf
  | some p =>
    rcases p with ⟨a, sk⟩
    rw [hp] at hf; dsimp only at hf
    split_ifs at hf with hsk
    · subst hsk
      injection hf with hpair
      have h0 : (prfAddrSeeds a).1 = s0 := congrArg Prod.fst hpair
      have h1 : (prfAddrSeeds a).2 = os1 := congrArg Prod.snd hpair
      have hq := query_eq_prfQuery_of_prfFrame hp
      refine ⟨?_, fun s1 hs1 => ?_⟩
      · rw [← h0, seedPrfAddr_of_prfAddrSeeds_fst]; exact hq
      · rw [seedPrfAddr_of_prfAddrSeeds_snd (h1.trans hs1)]; exact hq

theorem prfFrameSk_seeds_ne {skSeed : BitVec 128} {q : Query} {s0 s1 : Seed}
    (hf : prfFrameSk skSeed q = some (s0, some s1)) : s0 ≠ s1 := by
  unfold prfFrameSk at hf
  cases hp : prfFrame q with
  | none => rw [hp] at hf; cases hf
  | some p =>
    rcases p with ⟨a, sk⟩
    rw [hp] at hf; dsimp only at hf
    split_ifs at hf with hsk
    · injection hf with hpair
      have h0 : (prfAddrSeeds a).1 = s0 := congrArg Prod.fst hpair
      have h1 : (prfAddrSeeds a).2 = some s1 := congrArg Prod.snd hpair
      rw [← h0]
      exact prfAddrSeeds_ne h1

theorem prfFrameSk_of_prfFrame {skSeed : BitVec 128} {q : Query} {a : PrfAddr}
    (h : prfFrame q = some (a, skSeed)) : prfFrameSk skSeed q = some (prfAddrSeeds a) := by
  unfold prfFrameSk; rw [h]; dsimp only; rw [if_pos rfl]

theorem prfFrameSk_prfQuery (a : PrfAddr) (skSeed : BitVec 128) :
    prfFrameSk skSeed (prfQuery a skSeed) = some (prfAddrSeeds a) :=
  prfFrameSk_of_prfFrame (prfFrame_prfQuery a skSeed)

theorem prfFrameSk_eq_none_of_prfFrame_none {skSeed : BitVec 128} {q : Query}
    (h : prfFrame q = none) : prfFrameSk skSeed q = none := by
  unfold prfFrameSk; rw [h]

/-! ### 5. Circuit DAG Topological Depth (`labelDepth` & `labelDepth_parent_lt`) -/

/-- Strict topological depth of every `Label` in the `Cubic3S` circuit DAG. -/
def labelDepth : Label → Nat
  | .inl _ => 0
  | .inr (.ftsTermLeafGuard _ _ _ st) => 1 + st.val
  | .inr (.ftsTermLeaf _ _ _) => 12
  | .inr (.ftsTermEdgeGuard _ _ j _ st) => 13 + (1 - j.val) * 8 + st.val
  | .inr (.ftsTermNode _ _ j _) => 20 + (1 - j.val) * 8
  | .inr (.ftsMidEdgeGuard _ s _ j _ st) => 29 + (15 - s.val) * 24 + (2 - j.val) * 8 + st.val
  | .inr (.ftsMidNode _ s _ j _) => 29 + (15 - s.val) * 24 + (2 - j.val) * 8 + 7
  | .inr (.ftsUpper _ k _) => 413 + k.val
  | .inr (.htF _ _ _ _ st) => 1 + st.val
  | .inr (.htLeaf _ _ _) => 100
  | .inr (.htH _ _ h _) => 101 + h.val

theorem htMaxStep_le_65 (l ci : Nat) (hl : l < D_LAYERS) : htMaxStep l ci ≤ 65 := by
  unfold htMaxStep htBase
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> (unfold htWLo; split_ifs <;> decide)

theorem labelDepth_parent_lt (s : Site) {lbl : Label} (h : lbl ∈ parents s) :
    labelDepth lbl < labelDepth (.inr s) := by
  cases s with
  | ftsTermLeafGuard pos who leaf st =>
    simp only [parents, List.mem_singleton] at h; subst h
    rcases st with ⟨st, hst⟩
    cases st with
    | zero => simp [ftsTermLeafLabel, labelDepth]
    | succ k => simp [ftsTermLeafLabel, labelDepth]
  | ftsTermLeaf pos who leaf =>
    simp only [parents, List.mem_singleton] at h; subst h
    simp [labelDepth, CAPS_TERM_2]
  | ftsTermEdgeGuard pos who j idx st =>
    simp only [parents, List.mem_singleton] at h; subst h
    have hj := j.isLt; unfold L_TERM at hj
    rcases st with ⟨st, hst⟩
    cases st with
    | zero =>
      simp only [ftsTermEdgeLabel]
      split_ifs with hj1
      · simp [labelDepth, hj1]
      · simp [labelDepth]; omega
    | succ k =>
      simp [ftsTermEdgeLabel, labelDepth]
  | ftsTermNode pos who j pidx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at h
    have hj := j.isLt; unfold L_TERM at hj
    have hcap : termCap j.val = 7 := by
      have : j.val = 0 ∨ j.val = 1 := by omega
      rcases this with h0 | h0 <;> simp [termCap, CAPS_TERM_0, CAPS_TERM_1, h0]
    rcases h with rfl | rfl <;> (simp [labelDepth, hcap]; omega)
  | ftsMidEdgeGuard pos s who j idx st =>
    simp only [parents, List.mem_singleton] at h; subst h
    have hs := s.isLt; unfold R_MID at hs
    have hj := j.isLt; unfold L_MID at hj
    rcases st with ⟨st, hst⟩
    cases st with
    | zero =>
      simp only [ftsMidEdgeLabel]
      split_ifs with hj2 hj1
      · unfold ftsOwnerRootSite
        split_ifs with hs1
        · unfold R_MID at hs1; simp [labelDepth, hj2]; omega
        · unfold R_MID at hs1; simp [labelDepth, hj2]; omega
      · simp [labelDepth, hj1]
      · have hj0 : j.val = 0 := by omega
        simp [labelDepth, hj0]
    | succ k =>
      simp [ftsMidEdgeLabel, labelDepth]
  | ftsMidNode pos s who j pidx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at h
    have hcap : midPhysCap j.val = 7 := by
      have hj := j.isLt; unfold L_MID at hj
      have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases this with h0 | h0 | h0 <;> simp [midPhysCap, PHYS_MID_0, PHYS_MID_1, PHYS_MID_2, h0]
    rcases h with rfl | rfl <;> simp [labelDepth, hcap]
  | ftsUpper pos k pidx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases k with ⟨k, hk⟩
    cases k with
    | zero => rcases h with rfl | rfl <;> simp [ftsUpperSite, labelDepth]
    | succ k' => rcases h with rfl | rfl <;> simp [ftsUpperSite, labelDepth]
  | htF l tree leaf ci st =>
    simp only [parents, List.mem_singleton] at h; subst h
    rcases st with ⟨st, hst⟩
    cases st with
    | zero => simp [htChainLabel, labelDepth]
    | succ k => simp [htChainLabel, labelDepth]
  | htLeaf l tree leaf =>
    simp only [parents] at h
    split_ifs at h with hlt
    · simp only [List.mem_map, List.mem_finRange, true_and] at h
      rcases h with ⟨ci, rfl⟩
      have hmax := htMaxStep_le_65 l.val ci.val l.isLt
      have hpos := htMaxStep_pos l.val ci.val
      simp [labelDepth]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [labelDepth]
  | htH l tree hh idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases hh with ⟨hh, hhh⟩
    cases hh with
    | zero => rcases h with rfl | rfl <;> simp [htTreeSite, labelDepth]
    | succ h' => rcases h with rfl | rfl <;> simp [htTreeSite, labelDepth]

/-! ### 6. Merged `H_wots` Child Sites -/

private theorem htHeight_sub2_lt {l : Nat} (hl : l < 3) : htHeight l - 2 < htHeight l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

private theorem two_le_pow_htHeight_sub {l : Nat} (hl : l < 3) :
    2 ≤ 2 ^ (htHeight l - 1 - (htHeight l - 2)) := by
  have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

/-- The `0` or `2` circuit `Site`s whose labels form `honestMsgChild v w`. -/
def honestMsgChildSites (w : WotsLeaf) : List Site :=
  if hl0 : w.l.val = 0 then
    let posVal := w.tree.val * 512 + w.leaf.val
    if hp : posVal < HT_INST then
      [.ftsUpper ⟨posVal, hp⟩ ⟨1, by decide⟩ ⟨0, by decide⟩,
       .ftsUpper ⟨posVal, hp⟩ ⟨1, by decide⟩ ⟨1, by decide⟩]
    else []
  else
    let lp : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    have hlp3 : lp.val < 3 := by dsimp [lp]; have := w.l.isLt; unfold D_LAYERS at *; omega
    let cTreeVal := w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
    have hcTree : cTreeVal < 2 ^ htTreeBits lp.val := by
      have htb := htTreeBits_eq_add lp.val hlp3
      have hsucc : lp.val + 1 = w.l.val := by dsimp [lp]; omega
      rw [hsucc] at htb
      rw [htb, pow_add, Nat.mul_comm]
      have h1 : (w.tree.val + 1) * 2 ^ htHeight w.l.val ≤ 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt w.tree.isLt)
      have h2 := w.leaf.isLt
      have h3 : w.tree.val * 2 ^ htHeight w.l.val + 2 ^ htHeight w.l.val =
          (w.tree.val + 1) * 2 ^ htHeight w.l.val := by ring
      omega
    let cTree : Fin (2 ^ htTreeBits lp.val) := ⟨cTreeVal, hcTree⟩
    let hTop : Fin (htHeight lp.val) := ⟨htHeight lp.val - 2, htHeight_sub2_lt hlp3⟩
    [.htH lp cTree hTop ⟨0, lt_of_lt_of_le (by decide) (two_le_pow_htHeight_sub hlp3)⟩,
     .htH lp cTree hTop ⟨1, lt_of_lt_of_le (by decide) (two_le_pow_htHeight_sub hlp3)⟩]

/-- `honestMsgChild v w` depends only on `v.av` at `honestMsgChildSites w`. -/
theorem honestMsgChild_congr {v1 v2 : CircuitVals} {w : WotsLeaf}
    (h : ∀ s ∈ honestMsgChildSites w, v1.av s = v2.av s) :
    honestMsgChild v1 w = honestMsgChild v2 w := by
  unfold honestMsgChild
  unfold honestMsgChildSites at h
  by_cases hl0 : w.l.val = 0
  · simp only [hl0, ↓reduceDIte] at h ⊢
    by_cases hp : w.tree.val * 512 + w.leaf.val < HT_INST
    · simp only [hp, ↓reduceDIte, forestChildren, labelNode, siteRed] at h ⊢
      have h0 := h _ (List.mem_cons_self ..)
      have h1 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [h0, h1]
    · simp only [hp, ↓reduceDIte]
  · simp only [hl0, ↓reduceDIte, labelNode, siteRed] at h ⊢
    have h0 := h _ (List.mem_cons_self ..)
    have h1 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [h0, h1]

end ShrincsGolfCandidate.Cubic3S.Security.Sim
