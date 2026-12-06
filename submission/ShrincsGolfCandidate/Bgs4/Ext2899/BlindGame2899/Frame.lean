import ShrincsGolfCandidate.Bgs4.Security.Circuit

/-!
# `S = 2,882 B` blind game, §1: exact query framing and secret extraction (`BlindGame2899/Frame.lean`)

EXT-13 port of Wave D's `Security/BlindGame.lean` §1 onto EXT-6's 2,882 B core and EXT-8's `Circuit`.
Two frames change shape relative to Wave D:

* `hMsgFrame` recovers the raw 97-bit `R : RVal` (words 1..2: `R[0,64)`, `R[64,97)`) instead of a `Node`.
* `wotsFrame` recovers the merged `H_wots` input: the two child nodes `(left, right)` of the child tree's root
  (words 2..5 plus the hi bits `w0[48]`, `w0[49]`) instead of a 256-bit root.

Everything else (`prfMsgFrame`, `prfSeedsOfQuery`, `extractSkSeed`, `extractSkPrf`) is Wave D's, unchanged.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- WOTS+C search vector length across `d = 4` HT layers (`2^23`); the per-layer caps are the
    counter radices `htMaxCtr l = htRadix l < 2^23`. -/
def M_WOTS : Nat := 2 ^ 23

/-- Per-layer HT search cap inside `Fin mWots` (`htRadix l` when `mWots = M_WOTS`). -/
def htSearchCap (mWots l : Nat) : Nat := min mWots (htRadix l)

theorem htSearchCap_le (mWots l : Nat) : htSearchCap mWots l ≤ mWots := Nat.min_le_left _ _

theorem htSearchCap_M_WOTS (l : Nat) (hl : l < D_LAYERS) :
    htSearchCap M_WOTS l = htMaxCtr l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem M_WOTS_le_pow24 : M_WOTS ≤ 2 ^ 24 := by decide

/-! ### 1. Exact Query Framing for Tags 1–4 and Secret Extraction -/

/-- Pack two 64-bit little-endian words into a 128-bit bitvector. -/
def pack2Words (w0 w1 : BitVec 64) : BitVec 128 := w1 ++ w0

/-- Pack four 64-bit little-endian words into a 256-bit message. -/
def pack4Words (w0 w1 w2 w3 : BitVec 64) : Message :=
  BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))

theorem pack2Words_extract (x : BitVec 128) :
    pack2Words (x.extractLsb' 0 64) (x.extractLsb' 64 64) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack2Words, BitVec.getLsbD_append]
  by_cases hlt : i < 64
  · simp [hlt]
  · simp [hlt, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem pack4Words_extract (m : Message) :
    pack4Words (m.extractLsb' 0 64) (m.extractLsb' 64 64)
      (m.extractLsb' 128 64) (m.extractLsb' 192 64) = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack4Words, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [h64, show i < 128 by omega]
  · by_cases h128 : i < 128
    · simp [h64, h128, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
    · by_cases h192 : i < 192
      · simp [h128, show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega]
      · simp [h128, show ¬ (i - 128 < 64) by omega, show i - 128 - 64 < 64 by omega,
          show 192 + (i - 128 - 64) = i by omega]

/-- Extract the candidate 128-bit `skSeed` from words 2..3 of a `TAG_PRF` query. -/
def extractSkSeed (q : Query) : BitVec 128 :=
  pack2Words (unpackWord q.2 2) (unpackWord q.2 3)

/-- Extract the candidate 128-bit `skPrf` from words 1..2 of a `TAG_PRF_MSG` query. -/
def extractSkPrf (q : Query) : BitVec 128 :=
  pack2Words (unpackWord q.2 1) (unpackWord q.2 2)

/-- Extract the candidate 256-bit `Message` from words 3..6 of a `TAG_PRF_MSG` or `TAG_H_MSG` query. -/
def extractMsg36 (q : Query) : Message :=
  pack4Words (unpackWord q.2 3) (unpackWord q.2 4) (unpackWord q.2 5) (unpackWord q.2 6)

theorem extractSkSeed_wirePrf (isBgs : Bool) (l w1 i1 i2 : Nat) (skSeed : BitVec 128) :
    extractSkSeed (wirePrf isBgs l w1 i1 i2 skSeed) = skSeed := by
  unfold extractSkSeed wirePrf
  rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
  simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
    show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
    ↓reduceIte]
  exact pack2Words_extract skSeed

@[simp] theorem extractSkSeed_wirePrfHt (l tr lf p : Nat) (skSeed : BitVec 128) :
    extractSkSeed (wirePrfHt l tr lf p skSeed) = skSeed :=
  extractSkSeed_wirePrf false l tr lf p skSeed

@[simp] theorem extractSkSeed_wireBgsPrf (pos bkt l own p : Nat) (skSeed : BitVec 128) :
    extractSkSeed (wireBgsPrf pos bkt l own p skSeed) = skSeed :=
  extractSkSeed_wirePrf true l (bgsWord1 pos bkt own) p 0 skSeed

theorem extractSkSeed_of_prfFrame {skSeed : BitVec 128} {q : Query} {res : Seed × Option Seed}
    (hf : prfFrame skSeed q = some res) :
    queryTag q = TAG_PRF ∧ extractSkSeed q = skSeed := by
  refine ⟨queryTag_eq_prf_of_prfFrame hf, ?_⟩
  rcases res with ⟨s0, os1⟩
  rw [(wirePrf_of_prfFrame hf).1]
  cases s0 <;> simp only [seedPrfQuery, extractSkSeed_wireBgsPrf, extractSkSeed_wirePrfHt]

theorem extractSkPrf_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    extractSkPrf (wirePrfMsg skPrf msg) = skPrf := by
  unfold extractSkPrf wirePrfMsg
  rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
  simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
  exact pack2Words_extract skPrf

theorem extractMsg36_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    extractMsg36 (wirePrfMsg skPrf msg) = msg := by
  unfold extractMsg36 wirePrfMsg
  rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide),
      query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
  simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
    show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide,
    show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide,
    show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide, show (6 : Nat) ≠ 2 by decide, show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide,
    ↓reduceIte]
  exact pack4Words_extract msg

/-- Decidable inverse of `wirePrfMsg skPrf`. -/
def prfMsgFrame (skPrf : BitVec 128) (q : Query) : Option Message :=
  let msg := extractMsg36 q
  if q = wirePrfMsg skPrf msg then some msg else none

theorem prfMsgFrame_wirePrfMsg (skPrf : BitVec 128) (msg : Message) :
    prfMsgFrame skPrf (wirePrfMsg skPrf msg) = some msg := by
  unfold prfMsgFrame
  rw [extractMsg36_wirePrfMsg, if_pos rfl]

theorem wirePrfMsg_of_prfMsgFrame {skPrf : BitVec 128} {q : Query} {msg : Message}
    (hf : prfMsgFrame skPrf q = some msg) :
    q = wirePrfMsg skPrf msg := by
  unfold prfMsgFrame at hf
  dsimp only at hf
  generalize hm_def : extractMsg36 q = m at hf
  by_cases h : q = wirePrfMsg skPrf m
  · simp only [h, ↓reduceIte, Option.some.injEq] at hf
    rw [← hf]; exact h
  · simp only [h, ↓reduceIte] at hf; cases hf

theorem queryTag_of_prfMsgFrame {skPrf : BitVec 128} {q : Query} {msg : Message}
    (hf : prfMsgFrame skPrf q = some msg) :
    queryTag q = TAG_PRF_MSG ∧ extractSkPrf q = skPrf := by
  rw [wirePrfMsg_of_prfMsgFrame hf]
  exact ⟨queryTag_wirePrfMsg skPrf msg, extractSkPrf_wirePrfMsg skPrf msg⟩

/-- Reassemble the raw 97-bit `R` from words 1..2 of a `TAG_H_MSG` query (`R[0,64) ‖ R[64,97)`). -/
def rOfWords (w1 w2 : BitVec 64) : RVal := BitVec.cast (by decide) (w2.extractLsb' 0 33 ++ w1)

theorem rOfWords_extract (r : RVal) :
    rOfWords (r.extractLsb' 0 64) ((r.extractLsb' 64 33).setWidth 64) = r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rOfWords, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hlt : i < 64
  · simp [hlt]
  · have h33 : i - 64 < 33 := by omega
    simp [hlt, h33, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

/-- Decidable inverse of `wireHMsg` (recovers the raw 97-bit `R` and `msg`). -/
def hMsgFrame (q : Query) : Option (RVal × Message) :=
  let r := rOfWords (unpackWord q.2 1) (unpackWord q.2 2)
  let msg := extractMsg36 q
  if q = wireHMsg r msg then some (r, msg) else none

private theorem extractMsg36_words (q : Query) (msg : Message)
    (h3 : unpackWord q.2 3 = msg.extractLsb' 0 64) (h4 : unpackWord q.2 4 = msg.extractLsb' 64 64)
    (h5 : unpackWord q.2 5 = msg.extractLsb' 128 64) (h6 : unpackWord q.2 6 = msg.extractLsb' 192 64) :
    extractMsg36 q = msg := by
  unfold extractMsg36; rw [h3, h4, h5, h6]; exact pack4Words_extract msg

theorem hMsgFrame_wireHMsg (r : RVal) (msg : Message) :
    hMsgFrame (wireHMsg r msg) = some (r, msg) := by
  unfold hMsgFrame
  have hw : ∀ j, j < 8 → unpackWord (wireHMsg r msg).2 j =
      (if j = 0 then BitVec.ofNat 64 TAG_H_MSG
      else if j = 1 then r.extractLsb' 0 64
      else if j = 2 then (r.extractLsb' 64 33).setWidth 64
      else if j = 3 then msg.extractLsb' 0 64
      else if j = 4 then msg.extractLsb' 64 64
      else if j = 5 then msg.extractLsb' 128 64
      else if j = 6 then msg.extractLsb' 192 64
      else 0) := by
    intro j hj; rw [wireHMsg, query_word 1 (by decide) _ (by omega)]
  have hr : rOfWords (unpackWord (wireHMsg r msg).2 1) (unpackWord (wireHMsg r msg).2 2) = r := by
    rw [hw 1 (by decide), hw 2 (by decide)]
    simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      ↓reduceIte]
    exact rOfWords_extract r
  have hm : extractMsg36 (wireHMsg r msg) = msg :=
    extractMsg36_words _ msg (by rw [hw 3 (by decide)]; rfl) (by rw [hw 4 (by decide)]; rfl)
      (by rw [hw 5 (by decide)]; rfl) (by rw [hw 6 (by decide)]; rfl)
  dsimp only
  rw [hr, hm, if_pos rfl]

theorem wireHMsg_of_hMsgFrame {q : Query} {r : RVal} {msg : Message}
    (hf : hMsgFrame q = some (r, msg)) : q = wireHMsg r msg := by
  unfold hMsgFrame at hf
  dsimp only at hf
  split_ifs at hf with hq
  simp only [Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  exact hq

theorem queryTag_of_hMsgFrame {q : Query} {res : RVal × Message}
    (hf : hMsgFrame q = some res) :
    queryTag q = TAG_H_MSG := by
  rcases res with ⟨r, m⟩
  rw [wireHMsg_of_hMsgFrame hf]
  exact queryTag_wireHMsg r m

/-- Decidable inverse of the merged `wireHWots` on valid `WotsLeaf` addresses
    (recovers `(w, ctr < 2^24, left, right)`). -/
def wotsFrame (q : Query) : Option (WotsLeaf × Nat × Node × Node) :=
  let w0 := (unpackWord q.2 0).toNat
  let l := (w0 / 2 ^ 8) % 16
  let leaf := (w0 / 2 ^ 12) % 4096
  let ctr := (w0 / 2 ^ 24) % 2 ^ 24
  let tree := (unpackWord q.2 1).toNat
  let lt := mkNodeWords (unpackWord q.2 2) (unpackWord q.2 3) (decide (w0 / 2 ^ 48 % 2 = 1))
  let rt := mkNodeWords (unpackWord q.2 4) (unpackWord q.2 5) (decide (w0 / 2 ^ 49 % 2 = 1))
  if hl : l < D_LAYERS then
    if htr : tree < 2 ^ htTreeBits l then
      if hlf : leaf < 2 ^ htHeight l then
        if q = wireHWots l tree leaf ctr lt rt then
          some (⟨⟨l, hl⟩, ⟨tree, htr⟩, ⟨leaf, hlf⟩⟩, ctr, lt, rt)
        else none
      else none
    else none
  else none

private theorem nodeHiBit_le_one' (x : Node) : nodeHiBit x ≤ 1 := by unfold nodeHiBit; split <;> omega

private theorem decide_hiBit (x : Node) (n : Nat) (hn : n % 2 = nodeHiBit x) :
    decide (n % 2 = 1) = nodeHi x := by
  rw [hn]; unfold nodeHiBit; cases nodeHi x <;> decide

theorem wotsFrame_wireHWots (w : WotsLeaf) (ctr : Nat) (lt rt : Node) :
    wotsFrame (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt) =
      some (w, ctr % 2 ^ 24, lt, rt) := by
  have hw : ∀ j, j < 8 → unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 j =
      (if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (w.l.val % 16) * 2 ^ 8 + (w.leaf.val % 4096) * 2 ^ 12 +
        (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49)
      else if j = 1 then BitVec.ofNat 64 w.tree.val
      else if j = 2 then nodeLo0 lt
      else if j = 3 then nodeLo1 lt
      else if j = 4 then nodeLo0 rt
      else if j = 5 then nodeLo1 rt
      else 0) := by
    intro j hj; rw [wireHWots, query_word 1 (by decide) _ (by omega)]
  have hl16 : w.l.val < 16 := lt_trans w.l.isLt (by decide)
  have hlf4096 : w.leaf.val < 4096 :=
    lt_of_lt_of_le w.leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten w.l.val)) (by decide))
  have htr64 : w.tree.val < 2 ^ 64 :=
    lt_of_lt_of_le w.tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 w.l.val) (by decide)))
  have hbl := nodeHiBit_le_one' lt
  have hbr := nodeHiBit_le_one' rt
  have hcLt : ctr % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
  have hw0Nat : (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 0).toNat =
      4 + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49 := by
    rw [hw 0 (by decide)]
    simp only [↓reduceIte, BitVec.toNat_ofNat, TAG_H_WOTS, Nat.mod_eq_of_lt hl16, Nat.mod_eq_of_lt hlf4096]
    have hlt : 4 + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49 < 2 ^ 64 := by omega
    exact Nat.mod_eq_of_lt hlt
  have hL : (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 0).toNat / 2 ^ 8 % 16 = w.l.val := by
    rw [hw0Nat]; omega
  have hLf : (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 0).toNat / 2 ^ 12 % 4096 = w.leaf.val := by
    rw [hw0Nat]; omega
  have hC : (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 0).toNat / 2 ^ 24 % 2 ^ 24 = ctr % 2 ^ 24 := by
    rw [hw0Nat]; omega
  have hB48 : decide ((unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 0).toNat / 2 ^ 48 % 2 = 1) =
      nodeHi lt := by
    apply decide_hiBit; rw [hw0Nat]; omega
  have hB49 : decide ((unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 0).toNat / 2 ^ 49 % 2 = 1) =
      nodeHi rt := by
    apply decide_hiBit; rw [hw0Nat]; omega
  have hTr : (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 1).toNat = w.tree.val := by
    rw [hw 1 (by decide)]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htr64]
  have hLt : mkNodeWords (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 2)
      (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 3) (nodeHi lt) = lt := by
    rw [hw 2 (by decide), hw 3 (by decide)]
    simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
    exact mkNodeWords_eta lt
  have hRt : mkNodeWords (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 4)
      (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt).2 5) (nodeHi rt) = rt := by
    rw [hw 4 (by decide), hw 5 (by decide)]
    simp only [show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide,
      show (4 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide,
      show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte]
    exact mkNodeWords_eta rt
  have hmod : wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt =
      wireHWots w.l.val w.tree.val w.leaf.val (ctr % 2 ^ 24) lt rt := by
    unfold wireHWots; simp only [Nat.mod_mod]
  unfold wotsFrame
  dsimp only
  rw [hB48, hB49, hLt, hRt, hL, hLf, hC, hTr]
  simp only [w.l.isLt, w.tree.isLt, w.leaf.isLt, ↓reduceDIte, ← hmod, ↓reduceIte]

theorem wireHWots_of_wotsFrame {q : Query} {w : WotsLeaf} {ctr : Nat} {lt rt : Node}
    (hf : wotsFrame q = some (w, ctr, lt, rt)) :
    q = wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt ∧ ctr < 2 ^ 24 := by
  unfold wotsFrame at hf
  dsimp only at hf
  split_ifs at hf with hl htr hlf hq
  injection hf with hp
  rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
  rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
  rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
  exact ⟨hq, Nat.mod_lt _ (by decide)⟩

theorem queryTag_of_wotsFrame {q : Query} {res : WotsLeaf × Nat × Node × Node}
    (hf : wotsFrame q = some res) :
    queryTag q = TAG_H_WOTS := by
  rcases res with ⟨w, c, lt, rt⟩
  rw [(wireHWots_of_wotsFrame hf).1]
  exact queryTag_wireHWots _ _ _ _ _ _

/-- Helper for `prfSeedsOfQuery` taking already-extracted header fields. -/
def prfSeedsFromFields (kind layer word1 idx1 idx2 : Nat) : List Seed :=
  if kind = 1 then
    let pos := word1 % 2 ^ 40
    let bkt := (word1 / 2 ^ 40) % 2 ^ 8
    let owner := word1 / 2 ^ 48
    if hlay : layer < BGS_R then
      if hpos : pos < 2 ^ H_TOTAL then
        if hbkt : bkt = 0 then
          if hown : owner < BGS_OWNERS_NEXT then
            if hp : idx1 < BGS_T / 2 then
              [.bgs ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨2 * idx1, by unfold BGS_T at *; omega⟩,
               .bgs ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨2 * idx1 + 1, by unfold BGS_T at *; omega⟩]
            else []
          else []
        else []
      else []
    else []
  else if kind = 0 then
    if hl : layer < D_LAYERS then
      if htr : word1 < 2 ^ htTreeBits layer then
        if hlf : idx1 < 2 ^ htHeight layer then
          if hp : idx2 < (htL layer + 1) / 2 then
            let s0 : Seed := .ht ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩ ⟨2 * idx2, by dsimp only; omega⟩
            if h1 : 2 * idx2 + 1 < htL layer then
              [s0, .ht ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩ ⟨2 * idx2 + 1, h1⟩]
            else [s0]
          else []
        else []
      else []
    else []
  else []

/-- Exact list of `Seed`s recovered from query `q` without knowing `skSeed`. -/
def prfSeedsOfQuery (q : Query) : List Seed :=
  let w0 := (unpackWord q.2 0).toNat
  let w1 := (unpackWord q.2 1).toNat
  prfSeedsFromFields ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 16) w1
    ((w0 / 2 ^ 16) % 4096) ((w0 / 2 ^ 28) % 32)

private theorem prfSeedsFromFields_mem_of_prfFrameFromFields {skSeed : BitVec 128} {q : Query}
    {kind layer word1 idx1 idx2 : Nat} {s0 : Seed} {os1 : Option Seed}
    (hf : prfFrameFromFields skSeed q kind layer word1 idx1 idx2 = some (s0, os1)) :
    s0 ∈ prfSeedsFromFields kind layer word1 idx1 idx2 ∧
      (∀ s1, os1 = some s1 → s1 ∈ prfSeedsFromFields kind layer word1 idx1 idx2) := by
  unfold prfFrameFromFields at hf
  unfold prfSeedsFromFields
  dsimp only at hf ⊢
  by_cases hk1 : kind = 1
  · rw [if_pos hk1] at hf ⊢
    by_cases hlay : layer < BGS_R
    · rw [dif_pos hlay] at hf ⊢
      by_cases hpos : word1 % 2 ^ 40 < 2 ^ H_TOTAL
      · rw [dif_pos hpos] at hf ⊢
        by_cases hbkt : (word1 / 2 ^ 40) % 2 ^ 8 = 0
        · rw [dif_pos hbkt] at hf ⊢
          by_cases hown : word1 / 2 ^ 48 < BGS_OWNERS_NEXT
          · rw [dif_pos hown] at hf ⊢
            by_cases hp : idx1 < BGS_T / 2
            · rw [dif_pos hp] at hf ⊢
              by_cases hq : q = wireBgsPrf (word1 % 2 ^ 40) 0 layer (word1 / 2 ^ 48) idx1 skSeed
              · rw [if_pos hq] at hf
                injection hf with hpair
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                refine ⟨by simp, fun s1 hs1 => ?_⟩
                injection hs1 with hs1'; subst hs1'; simp
              · rw [if_neg hq] at hf; cases hf
            · rw [dif_neg hp] at hf; cases hf
          · rw [dif_neg hown] at hf; cases hf
        · rw [dif_neg hbkt] at hf; cases hf
      · rw [dif_neg hpos] at hf; cases hf
    · rw [dif_neg hlay] at hf; cases hf
  · rw [if_neg hk1] at hf ⊢
    by_cases hk0 : kind = 0
    · rw [if_pos hk0] at hf ⊢
      by_cases hl : layer < D_LAYERS
      · rw [dif_pos hl] at hf ⊢
        by_cases htr : word1 < 2 ^ htTreeBits layer
        · rw [dif_pos htr] at hf ⊢
          by_cases hlf : idx1 < 2 ^ htHeight layer
          · rw [dif_pos hlf] at hf ⊢
            by_cases hp : idx2 < (htL layer + 1) / 2
            · rw [dif_pos hp] at hf ⊢
              by_cases hq : q = wirePrfHt layer word1 idx1 idx2 skSeed
              · rw [if_pos hq] at hf
                injection hf with hpair
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                by_cases h1 : 2 * idx2 + 1 < htL layer
                · rw [dif_pos h1]
                  refine ⟨by simp, fun s1 hs1 => ?_⟩
                  rw [dif_pos h1] at hs1; injection hs1 with hs1'; subst hs1'; simp
                · rw [dif_neg h1]
                  refine ⟨by simp, fun s1 hs1 => ?_⟩
                  rw [dif_neg h1] at hs1; cases hs1
              · rw [if_neg hq] at hf; cases hf
            · rw [dif_neg hp] at hf; cases hf
          · rw [dif_neg hlf] at hf; cases hf
        · rw [dif_neg htr] at hf; cases hf
      · rw [dif_neg hl] at hf; cases hf
    · rw [if_neg hk0] at hf; cases hf

theorem prfSeedsOfQuery_mem_of_prfFrame {skSeed : BitVec 128} {q : Query}
    {s0 : Seed} {os1 : Option Seed} (hf : prfFrame skSeed q = some (s0, os1)) :
    s0 ∈ prfSeedsOfQuery q ∧ (∀ s1, os1 = some s1 → s1 ∈ prfSeedsOfQuery q) :=
  prfSeedsFromFields_mem_of_prfFrameFromFields hf


end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
