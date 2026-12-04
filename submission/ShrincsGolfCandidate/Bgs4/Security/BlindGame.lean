import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy
import ShrincsGolfCandidate.Bgs4.Security.Circuit

/-!
# Ideal Strong-Unforgeability Proof for Bgs4-S1 (`BlindGame.lean`)

Proves `ideal_secure : IdealSecure (sizes := bgs4Sizes) idealProgram`, i.e., for every
adaptive adversary `adv : Adversary bgs4Sizes` and query budget `Q ≥ 1`:
  `Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤ Q / 2 ^ SECURITY_BITS`
where `SECURITY_BITS = 127` (`1 / 2^127 = 4 / 2^129`).

Architecture:
1. Exact decidable query framing for all 5 tags (`frame`, `prfFrame`, `prfMsgFrame`,
   `hMsgFrame`, `wotsFrame`) and secret extraction (`extractSkSeed`, `extractSkPrf`).
2. Upward-closed `Disclosed` predicate, `SignedConsistent`, and `no_forgery_when_good`
   (bridging `Circuit.localize_forgery` + `Circuit.eval_signIdeal_honest` via `h_ver`).
3. Budget trimming (`game idealProgram adv` → `gameTrimmed Q adv`, with `n := min Q LIFETIME`).
4. Full 5-tag overlay law (`fullOverlay_law`) and generic search-patching law (`patchAt_law`).
5. Detached / Blind lazy-to-eager coupling (`blind_eq_detached`) and identical-until-bad.
6. Uniform per-query potential bound (`≤ 3 / 2^129 + coverageDensity tape`) averaged over
   `sampleTape n` via `BgsOccupancy.expected_coverageDensity_le`.
-/

namespace ShrincsGolfCandidate.Bgs4.Security.BlindGame

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (hMsgCovered coverageDensity sampleGoodDigest)
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] treehashM searchLoop bgsUnrank decodeHMsg encodeGoodHMsg extractHMsgFiber

/-- Maximum per-layer WOTS+C search limit across `d = 4` HT layers (`2^24`).
    Layers `0, 1` use `htMaxCtr l = 2^23 = M_WOTS / 2`, layers `2, 3` use `2^24 = M_WOTS`. -/
def M_WOTS : Nat := 2 ^ 24

/-- Per-layer HT search cap inside `Fin mWots` (`2^23` for `l < 2`, `2^24` for `l ≥ 2` when `mWots = M_WOTS`). -/
def htSearchCap (mWots _l : Nat) : Nat := mWots / 2

theorem htSearchCap_le (mWots l : Nat) : htSearchCap mWots l ≤ mWots := by
  unfold htSearchCap
  exact Nat.div_le_self _ _

theorem htSearchCap_M_WOTS (l : Nat) (hl : l < D_LAYERS) :
    htSearchCap M_WOTS l = htMaxCtr l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem M_WOTS_le_pow24 : M_WOTS ≤ 2 ^ 24 := le_rfl

/-! ### 1. Exact Query Framing for Tags 1–4 and Secret Extraction -/

/-- Pack two 64-bit little-endian words into a 128-bit bitvector. -/
def pack2Words (w0 w1 : BitVec 64) : BitVec 128 := w1 ++ w0

/-- Pack four 64-bit little-endian words into a 256-bit message. -/
def pack4Words (w0 w1 w2 w3 : BitVec 64) : Message :=
  BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))

private theorem pack2Words_extract (x : BitVec 128) :
    pack2Words (x.extractLsb' 0 64) (x.extractLsb' 64 64) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack2Words, BitVec.getLsbD_append]
  by_cases hlt : i < 64
  · simp [hlt]
  · simp [hlt, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

private theorem pack4Words_extract (m : Message) :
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

/-- Decidable inverse of `wireHMsg` (recovers `(ctr < 2^32, r, msg)`). -/
def hMsgFrame (q : Query) : Option (Nat × BitVec 128 × Message) :=
  let ctr := (unpackWord q.2 0).toNat / 2 ^ 32
  let r := pack2Words (unpackWord q.2 1) (unpackWord q.2 2)
  let msg := extractMsg36 q
  if q = wireHMsg ctr r msg then some (ctr, r, msg) else none

theorem hMsgFrame_wireHMsg (ctr : Nat) (r : BitVec 128) (msg : Message) :
    hMsgFrame (wireHMsg ctr r msg) = some (ctr % 2 ^ 32, r, msg) := by
  unfold hMsgFrame
  have hw0 : unpackWord (wireHMsg ctr r msg).2 0 = BitVec.ofNat 64 (TAG_H_MSG + (ctr % 2 ^ 32) * 2 ^ 32) := by
    rw [wireHMsg, query_word 1 (by decide) _ (by decide)]; rfl
  have hctr : (unpackWord (wireHMsg ctr r msg).2 0).toNat / 2 ^ 32 = ctr % 2 ^ 32 := by
    rw [hw0, BitVec.toNat_ofNat]
    have hc : ctr % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hlt : TAG_H_MSG + (ctr % 2 ^ 32) * 2 ^ 32 < 2 ^ 64 := by unfold TAG_H_MSG; omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 32)]
    simp [TAG_H_MSG]
  have hr : pack2Words (unpackWord (wireHMsg ctr r msg).2 1) (unpackWord (wireHMsg ctr r msg).2 2) = r := by
    unfold wireHMsg
    rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
    simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    exact pack2Words_extract r
  have hm : extractMsg36 (wireHMsg ctr r msg) = msg := by
    unfold extractMsg36 wireHMsg
    rw [query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide),
        query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
    simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
      show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide,
      show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide,
      show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide, show (6 : Nat) ≠ 2 by decide, show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide,
      ↓reduceIte]
    exact pack4Words_extract msg
  have hmod : wireHMsg ctr r msg = wireHMsg (ctr % 2 ^ 32) r msg := by
    unfold wireHMsg; simp only [Nat.mod_mod]
  dsimp only
  rw [hctr, hr, hm, if_pos hmod]

theorem wireHMsg_of_hMsgFrame {q : Query} {ctr : Nat} {r : BitVec 128} {msg : Message}
    (hf : hMsgFrame q = some (ctr, r, msg)) :
    q = wireHMsg ctr r msg ∧ ctr < 2 ^ 32 := by
  unfold hMsgFrame at hf
  dsimp only at hf
  split_ifs at hf with hq
  injection hf with hp
  rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
  rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
  refine ⟨hq, ?_⟩
  have hlt := (unpackWord q.2 0).isLt
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hlt (by norm_num))

theorem queryTag_of_hMsgFrame {q : Query} {res : Nat × BitVec 128 × Message}
    (hf : hMsgFrame q = some res) :
    queryTag q = TAG_H_MSG := by
  rcases res with ⟨c, r, m⟩
  rw [(wireHMsg_of_hMsgFrame hf).1]
  exact queryTag_wireHMsg c r m

/-- Decidable inverse of `wireHWots` on valid `WotsLeaf` addresses (recovers `(w, ctr < 2^24, nd)`). -/
def wotsFrame (q : Query) : Option (WotsLeaf × Nat × Node) :=
  let w0 := (unpackWord q.2 0).toNat
  let l := (w0 / 2 ^ 8) % 16
  let leaf := (w0 / 2 ^ 12) % 4096
  let ctr := (w0 / 2 ^ 24) % 2 ^ 24
  let hi := decide ((w0 / 2 ^ 48) % 2 = 1)
  let tree := (unpackWord q.2 1).toNat
  let nd := mkNodeWords (unpackWord q.2 2) (unpackWord q.2 3) hi
  if hl : l < D_LAYERS then
    if htr : tree < 2 ^ htTreeBits l then
      if hlf : leaf < 2 ^ htHeight l then
        if q = wireHWots l tree leaf ctr nd then
          some (⟨⟨l, hl⟩, ⟨tree, htr⟩, ⟨leaf, hlf⟩⟩, ctr, nd)
        else none
      else none
    else none
  else none

theorem wotsFrame_wireHWots (w : WotsLeaf) (ctr : Nat) (nd : Node) :
    wotsFrame (wireHWots w.l.val w.tree.val w.leaf.val ctr nd) =
      some (w, ctr % 2 ^ 24, nd) := by
  have hw0 : unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr nd).2 0 =
      BitVec.ofNat 64 (TAG_H_WOTS + (w.l.val % 16) * 2 ^ 8 + (w.leaf.val % 4096) * 2 ^ 12 +
        (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit nd * 2 ^ 48) := by
    rw [wireHWots, query_word 1 (by decide) _ (by decide)]; rfl
  have hl16 : w.l.val < 16 := lt_trans w.l.isLt (by decide)
  have hlf4096 : w.leaf.val < 4096 :=
    lt_of_lt_of_le w.leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten w.l.val)) (by decide))
  have htr64 : w.tree.val < 2 ^ 64 :=
    lt_of_lt_of_le w.tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 w.l.val) (by decide)))
  have hw0Nat : (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr nd).2 0).toNat =
      4 + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit nd * 2 ^ 48 := by
    rw [hw0, BitVec.toNat_ofNat, TAG_H_WOTS, Nat.mod_eq_of_lt hl16, Nat.mod_eq_of_lt hlf4096]
    have h1 : ctr % 2 ^ 24 ≤ 2 ^ 24 - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
    have h2 : nodeHiBit nd ≤ 1 := by unfold nodeHiBit; split <;> decide
    have hlt : 4 + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit nd * 2 ^ 48 < 2 ^ 64 := by
      have : 4 + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit nd * 2 ^ 48 ≤
          4 + 15 * 2 ^ 8 + 4095 * 2 ^ 12 + (2 ^ 24 - 1) * 2 ^ 24 + 1 * 2 ^ 48 := by gcongr <;> omega
      exact lt_of_le_of_lt this (by norm_num)
    exact Nat.mod_eq_of_lt hlt
  have hhb : nodeHiBit nd < 2 := by unfold nodeHiBit; split <;> decide
  have hcLt : ctr % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
  have hL : (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr nd).2 0).toNat / 2 ^ 8 % 16 = w.l.val := by
    rw [hw0Nat]; omega
  have hLf : (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr nd).2 0).toNat / 2 ^ 12 % 4096 = w.leaf.val := by
    rw [hw0Nat]; omega
  have hC : (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr nd).2 0).toNat / 2 ^ 24 % 2 ^ 24 = ctr % 2 ^ 24 := by
    rw [hw0Nat]; omega
  have hHi : decide ((unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr nd).2 0).toNat / 2 ^ 48 % 2 = 1) = nodeHi nd := by
    rw [hw0Nat, show (4 + w.l.val * 2 ^ 8 + w.leaf.val * 2 ^ 12 + ctr % 2 ^ 24 * 2 ^ 24 + nodeHiBit nd * 2 ^ 48) / 2 ^ 48 % 2 = nodeHiBit nd by omega]
    unfold nodeHiBit; cases nodeHi nd <;> decide
  have hTr : (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr nd).2 1).toNat = w.tree.val := by
    rw [wireHWots, query_word 1 (by decide) _ (by decide)]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htr64]
  have hNd : mkNodeWords (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr nd).2 2)
      (unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr nd).2 3)
      (decide ((unpackWord (wireHWots w.l.val w.tree.val w.leaf.val ctr nd).2 0).toNat / 2 ^ 48 % 2 = 1)) = nd := by
    rw [hHi, wireHWots, query_word 1 (by decide) _ (by decide), query_word 1 (by decide) _ (by decide)]
    simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
    exact mkNodeWords_eta nd
  have hmod : wireHWots w.l.val w.tree.val w.leaf.val ctr nd =
      wireHWots w.l.val w.tree.val w.leaf.val (ctr % 2 ^ 24) nd := by
    unfold wireHWots; simp only [Nat.mod_mod]
  unfold wotsFrame
  dsimp only
  rw [hNd, hL, hLf, hC, hTr]
  simp only [w.l.isLt, w.tree.isLt, w.leaf.isLt, ↓reduceDIte, hmod, ↓reduceIte]

theorem wireHWots_of_wotsFrame {q : Query} {w : WotsLeaf} {ctr : Nat} {nd : Node}
    (hf : wotsFrame q = some (w, ctr, nd)) :
    q = wireHWots w.l.val w.tree.val w.leaf.val ctr nd ∧ ctr < 2 ^ 24 := by
  unfold wotsFrame at hf
  dsimp only at hf
  split_ifs at hf with hl htr hlf hq
  injection hf with hp
  rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
  rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
  exact ⟨hq, Nat.mod_lt _ (by decide)⟩

theorem queryTag_of_wotsFrame {q : Query} {res : WotsLeaf × Nat × Node}
    (hf : wotsFrame q = some res) :
    queryTag q = TAG_H_WOTS := by
  rcases res with ⟨w, c, nd⟩
  rw [(wireHWots_of_wotsFrame hf).1]
  exact queryTag_wireHWots _ _ _ _ _

/-- Helper for `prfSeedsOfQuery` taking already-extracted header fields. -/
def prfSeedsFromFields (kind layer word1 idx1 idx2 : Nat) : List Seed :=
  if kind = 1 then
    let pos := word1 % 2 ^ 40
    let bkt := (word1 / 2 ^ 40) % 2 ^ 8
    let owner := word1 / 2 ^ 48
    if hlay : layer < BGS_R then
      if hpos : pos < 2 ^ H_TOTAL then
        if hbkt : bkt = 0 then
          if hown : owner < BGS_T then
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
          by_cases hown : word1 / 2 ^ 48 < BGS_T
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

/-! ### 2. Upward-Closed `Disclosed`, `SignedConsistent`, and `no_forgery_when_good` -/

/-- Consistency between `signedDigests` and `signedWots` (both populated together on successful signs). -/
structure SignedConsistent (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) : Prop where
  ofDigest : ∀ gd ∈ sd, ∀ l : Fin D_LAYERS, (sw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩)).isSome
  toDigest : ∀ w, (sw w).isSome → ∃ gd ∈ sd, w = wotsLeafOfPos w.l ⟨gd.pos.toNat, gd.pos.isLt⟩
  validWots : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → wotsValid w.l.val cw0

/-- Exact upward-closed set of disclosed circuit labels given `sd` and `sw`. -/
def Disclosed (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) : Label → Prop
  | .inl (.bgs pos layer owner leaf) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧ gd.leaves layer = leaf ∧
        (bgsUnrank (gd.ranks layer) ⟨BGS_L, by decide⟩).val = bgsCap BGS_L
  | .inr (.bgsLeafChain pos layer owner leaf step) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧ gd.leaves layer = leaf ∧
        bgsCap BGS_L - (bgsUnrank (gd.ranks layer) ⟨BGS_L, by decide⟩).val ≤ step.val + 1
  | .inr (.bgsLeaf pos layer owner leaf) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧
        (gd.leaves layer = leaf ∨
          (siblingIdx (gd.leaves layer).val = leaf.val ∧
            (bgsUnrank (gd.ranks layer) ⟨5, by decide⟩).val = bgsCap 5))
  | .inr (.bgsEdgeChain pos layer owner depth nodeIdx step) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧
        ((gd.leaves layer).val / 2 ^ (5 - depth.val) = nodeIdx.val ∨
         (siblingIdx ((gd.leaves layer).val / 2 ^ (5 - depth.val)) = nodeIdx.val ∧
           bgsCap depth.val - (bgsUnrank (gd.ranks layer) ⟨depth.val, lt_trans depth.isLt (by decide)⟩).val ≤ step.val + 1))
  | .inr (.bgsNode pos layer owner depth nodeIdx) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧
        if depth.val = 0 then
          (openOwner gd layer = owner ∨
            (layer.val = 0 ∧ siblingIdx gd.uIdx.val = owner.val)) ∧
          nodeIdx.val = 0
        else
          openOwner gd layer = owner ∧
          ((gd.leaves layer).val / 2 ^ (BGS_L - depth.val) = nodeIdx.val ∨
            (siblingIdx ((gd.leaves layer).val / 2 ^ (BGS_L - depth.val)) = nodeIdx.val ∧
              (bgsUnrank (gd.ranks layer) ⟨depth.val - 1, by have := depth.isLt; unfold BGS_L at *; omega⟩).val = bgsCap (depth.val - 1)))
  | .inr (.bgsMerkle pos h idx) =>
      ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧
        (gd.uIdx.val / 2 ^ (h.val + 1) = idx.val ∨
         (h.val + 1 < BGS_U ∧ siblingIdx (gd.uIdx.val / 2 ^ (h.val + 1)) = idx.val))
  | .inl (.ht l tree leaf ci) =>
      ∃ ctr0 cw0, sw ⟨l, tree, leaf⟩ = some (ctr0, cw0) ∧
        htW l.val - 1 ≤ (cw0 ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)⟩).val
  | .inr (.htF l tree leaf ci step) =>
      ∃ ctr0 cw0, sw ⟨l, tree, leaf⟩ = some (ctr0, cw0) ∧
        htW l.val - 1 - (cw0 ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)⟩).val ≤ step.val + 1
  | .inr (.htLeaf l tree leaf) =>
      ∃ leaf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tree, leaf'⟩).isSome ∧
        (leaf'.val = leaf.val ∨ siblingIdx leaf'.val = leaf.val)
  | .inr (.htH l tree h idx) =>
      Site.htH l tree h idx = topRootSite ∨
      ∃ leaf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tree, leaf'⟩).isSome ∧
        (leaf'.val / 2 ^ (h.val + 1) = idx.val ∨
         (h.val + 1 < htHeight l.val ∧ siblingIdx (leaf'.val / 2 ^ (h.val + 1)) = idx.val))

private theorem siblingIdx_div_two (n : Nat) : siblingIdx n / 2 = n / 2 := by
  unfold siblingIdx; split_ifs <;> omega

theorem disclosed_topRootSite (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) :
    Disclosed sd sw (.inr topRootSite) :=
  Or.inl rfl

theorem disclosed_htDisclosed (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htW w.l.val - 1)
    (hd : Disclosed sd sw (htChainLabel w.l w.tree w.leaf ci st hst)) :
    ∃ ctr0 cw0, sw w = some (ctr0, cw0) ∧
      htW w.l.val - 1 - (cw0 ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 w.l.val)⟩).val ≤ st := by
  cases st with
  | zero =>
    rcases hd with ⟨ctr0, cw0, hsw, hle⟩
    exact ⟨ctr0, cw0, hsw, by omega⟩
  | succ k =>
    rcases hd with ⟨ctr0, cw0, hsw, hle⟩
    exact ⟨ctr0, cw0, hsw, hle⟩

theorem disclosed_bgsLeafDisclosed (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner leaf : Fin BGS_T)
    (st : Nat) (hst : st ≤ bgsCap BGS_L)
    (hd : Disclosed sd sw (bgsLeafLabel pos layer owner leaf st hst)) :
    ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧ gd.leaves layer = leaf ∧
      bgsCap BGS_L - (bgsUnrank (gd.ranks layer) ⟨BGS_L, by decide⟩).val ≤ st := by
  cases st with
  | zero =>
    rcases hd with ⟨gd, hmem, hpos, hown, hlf, hcap⟩
    exact ⟨gd, hmem, hpos, hown, hlf, by omega⟩
  | succ k =>
    rcases hd with ⟨gd, hmem, hpos, hown, hlf, hle⟩
    exact ⟨gd, hmem, hpos, hown, hlf, hle⟩

theorem disclosed_bgsEdgeDisclosed (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_T)
    (depth : Fin BGS_L) (nodeIdx : Fin (2 ^ (depth.val + 1))) (st : Nat) (hst : st ≤ bgsCap depth.val)
    (hd : Disclosed sd sw (bgsEdgeLabel pos layer owner depth nodeIdx st hst)) :
    ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧
      ((gd.leaves layer).val / 2 ^ (5 - depth.val) = nodeIdx.val ∨
        (siblingIdx ((gd.leaves layer).val / 2 ^ (5 - depth.val)) = nodeIdx.val ∧
          bgsCap depth.val - (bgsUnrank (gd.ranks layer) ⟨depth.val, lt_trans depth.isLt (by decide)⟩).val ≤ st)) := by
  cases st with
  | zero =>
    unfold bgsEdgeLabel at hd
    dsimp only at hd
    by_cases h5 : depth.val = 5
    · rw [dif_pos h5] at hd
      rcases hd with ⟨gd, hmem, hpos, hown, hlf | ⟨hsib, hcap⟩⟩
      · refine ⟨gd, hmem, hpos, hown, Or.inl ?_⟩
        simp [h5, congrArg Fin.val hlf]
      · refine ⟨gd, hmem, hpos, hown, Or.inr ⟨?_, ?_⟩⟩
        · simpa [h5] using hsib
        · have hfin : (⟨depth.val, lt_trans depth.isLt (by decide)⟩ : Fin 7) = ⟨5, by decide⟩ := Fin.ext h5
          rw [hfin, hcap]; simp [h5]
    · rw [dif_neg h5] at hd
      rcases hd with ⟨gd, hmem, hpos, hown⟩
      have hne0 : ¬ ((⟨depth.val + 1, by have := depth.isLt; unfold BGS_L at *; omega⟩ : Fin BGS_L).val = 0) := by
        dsimp only; omega
      rw [if_neg hne0] at hown
      rcases hown with ⟨hownEq, hEq | ⟨hsib, hcap⟩⟩
      · refine ⟨gd, hmem, hpos, hownEq, Or.inl ?_⟩
        simpa [show BGS_L - (depth.val + 1) = 5 - depth.val by unfold BGS_L; omega] using hEq
      · refine ⟨gd, hmem, hpos, hownEq, Or.inr ⟨?_, ?_⟩⟩
        · simpa [show BGS_L - (depth.val + 1) = 5 - depth.val by unfold BGS_L; omega] using hsib
        · simp only [show depth.val + 1 - 1 = depth.val by omega] at hcap
          have hfin : (⟨depth.val, by have := depth.isLt; unfold BGS_L at *; omega⟩ : Fin 7) =
              ⟨depth.val, lt_trans depth.isLt (by decide)⟩ := rfl
          rw [hfin] at hcap
          rw [hcap, Nat.sub_self]
  | succ k =>
    rcases hd with ⟨gd, hmem, hpos, hown, hdisj⟩
    exact ⟨gd, hmem, hpos, hown, hdisj⟩

theorem disclosed_upward (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (s : Site) (hp : ∀ u ∈ parents s, Disclosed sd sw u) :
    Disclosed sd sw (.inr s) := by
  cases s with
  | bgsLeafChain pos layer owner leaf step =>
    have h0 := hp (bgsLeafLabel pos layer owner leaf step.val (Nat.le_of_lt step.isLt)) (by simp [parents])
    rcases disclosed_bgsLeafDisclosed sd sw pos layer owner leaf step.val (Nat.le_of_lt step.isLt) h0 with
      ⟨gd, hm, hp', ho, hl, hle⟩
    exact ⟨gd, hm, hp', ho, hl, by omega⟩
  | bgsLeaf pos layer owner leaf =>
    have h0 := hp (.inr (.bgsLeafChain pos layer owner leaf ⟨bgsCap BGS_L - 1, by decide⟩)) (by
      unfold parents; dsimp only; split_ifs <;> simp)
    rcases h0 with ⟨gd, hm, hp', ho, hl, _⟩
    exact ⟨gd, hm, hp', ho, Or.inl hl⟩
  | bgsEdgeChain pos layer owner depth nodeIdx step =>
    have h0 := hp (bgsEdgeLabel pos layer owner depth nodeIdx step.val (by omega)) (by simp [parents])
    rcases disclosed_bgsEdgeDisclosed sd sw pos layer owner depth nodeIdx step.val (by omega) h0 with
      ⟨gd, hm, hp', ho, hEq | ⟨hsib, hle⟩⟩
    · exact ⟨gd, hm, hp', ho, Or.inl hEq⟩
    · exact ⟨gd, hm, hp', ho, Or.inr ⟨hsib, by omega⟩⟩
  | bgsNode pos layer owner depth idx =>
    have h2lt : 2 * idx.val < 2 ^ (depth.val + 1) := by
      have h1 := idx.isLt
      rw [pow_succ]; omega
    let cap1 : Fin (bgsCap depth.val) := ⟨bgsCap depth.val - 1, by have := bgsCap_pos depth.val; omega⟩
    have h0 := hp (.inr (.bgsEdgeChain pos layer owner depth ⟨2 * idx.val, h2lt⟩ cap1))
      (by dsimp only [cap1]; simp [parents])
    rcases h0 with ⟨gd, hm, hp', ho, hEq | ⟨hsib, _⟩⟩
    · have hdiv : (gd.leaves layer).val / 2 ^ (BGS_L - depth.val) = idx.val := by
        have hdl := depth.isLt; unfold BGS_L at hdl
        have hpow : 2 ^ (BGS_L - depth.val) = 2 ^ (5 - depth.val) * 2 := by
          rw [show BGS_L - depth.val = (5 - depth.val) + 1 by unfold BGS_L; omega, pow_succ]
        rw [hpow, ← Nat.div_div_eq_div_mul, hEq]; dsimp only; omega
      by_cases h0 : depth.val = 0
      · exact ⟨gd, hm, hp', by rw [if_pos h0]; exact ⟨Or.inl ho, Nat.lt_one_iff.mp (lt_of_lt_of_eq idx.isLt (by rw [h0, pow_zero]))⟩⟩
      · exact ⟨gd, hm, hp', by rw [if_neg h0]; exact ⟨ho, Or.inl hdiv⟩⟩
    · have hdiv2 : ((gd.leaves layer).val / 2 ^ (5 - depth.val)) / 2 = idx.val := by
        have := congrArg (· / 2) hsib
        rw [siblingIdx_div_two] at this
        dsimp only at this
        omega
      have hdiv : (gd.leaves layer).val / 2 ^ (BGS_L - depth.val) = idx.val := by
        have hdl := depth.isLt; unfold BGS_L at hdl
        have hpow : 2 ^ (BGS_L - depth.val) = 2 ^ (5 - depth.val) * 2 := by
          rw [show BGS_L - depth.val = (5 - depth.val) + 1 by unfold BGS_L; omega, pow_succ]
        rw [hpow, ← Nat.div_div_eq_div_mul]; exact hdiv2
      by_cases h0 : depth.val = 0
      · exact ⟨gd, hm, hp', by rw [if_pos h0]; exact ⟨Or.inl ho, Nat.lt_one_iff.mp (lt_of_lt_of_eq idx.isLt (by rw [h0, pow_zero]))⟩⟩
      · exact ⟨gd, hm, hp', by rw [if_neg h0]; exact ⟨ho, Or.inl hdiv⟩⟩
  | bgsMerkle pos h idx =>
    have h2lt : 2 * idx.val < 2 ^ (BGS_U - h.val) := by
      have h1 := idx.isLt
      have : 2 ^ (BGS_U - h.val) = 2 * 2 ^ (BGS_U - 1 - h.val) := by
        rw [show BGS_U - h.val = (BGS_U - 1 - h.val) + 1 by have := h.isLt; unfold BGS_U at *; omega, pow_succ, Nat.mul_comm]
      omega
    have h0 := hp (.inr (bgsMerkleSite pos h.val (2 * idx.val) (Nat.le_of_lt h.isLt) h2lt)) (by simp [parents])
    rcases h with ⟨hv, hlt⟩
    cases hv with
    | zero =>
      simp only [bgsMerkleSite, bgsOwnerRootSite, Disclosed] at h0
      rcases h0 with ⟨gd, hm, hp', hown, _⟩
      rcases hown with hEq | ⟨_, hSib⟩
      · simp only [openOwner, ↓reduceDIte] at hEq
        exact ⟨gd, hm, hp', Or.inl (by simp only [Nat.zero_add, pow_one, hEq]; omega)⟩
      · have hdiv := congrArg (· / 2) hSib
        rw [siblingIdx_div_two] at hdiv
        exact ⟨gd, hm, hp', Or.inl (by simp only [Nat.zero_add, pow_one]; omega)⟩
    | succ k =>
      simp only [bgsMerkleSite, Disclosed] at h0
      rcases h0 with ⟨gd, hm, hp', hEq | ⟨_, hSib⟩⟩
      · refine ⟨gd, hm, hp', Or.inl ?_⟩
        rw [pow_succ, ← Nat.div_div_eq_div_mul, hEq]; omega
      · refine ⟨gd, hm, hp', Or.inl ?_⟩
        have hdiv := congrArg (· / 2) hSib
        rw [siblingIdx_div_two] at hdiv
        dsimp only at hdiv ⊢
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
  | htF l tree leaf ci step =>
    have h0 := hp (htChainLabel l tree leaf ci step.val (by omega)) (by simp [parents])
    rcases step with ⟨sv, hsv⟩
    cases sv with
    | zero =>
      simp only [htChainLabel, Disclosed] at h0
      rcases h0 with ⟨ctr0, cw0, hsw, h63⟩
      exact ⟨ctr0, cw0, hsw, by omega⟩
    | succ k =>
      simp only [htChainLabel, Disclosed] at h0
      rcases h0 with ⟨ctr0, cw0, hsw, hle⟩
      exact ⟨ctr0, cw0, hsw, by dsimp only at hle ⊢; omega⟩
  | htLeaf l tree leaf =>
    have h0Lt : 0 < htL l.val := htL_pos l.val
    have h0 := hp (htChainLabel l tree leaf ⟨0, h0Lt⟩ (htW l.val - 1) le_rfl)
      (by simp only [parents, List.mem_map]; exact ⟨⟨0, h0Lt⟩, List.mem_finRange _, rfl⟩)
    rcases disclosed_htDisclosed sd sw ⟨l, tree, leaf⟩ ⟨0, h0Lt⟩ (htW l.val - 1) le_rfl h0 with
      ⟨ctr0, cw0, hsw, _⟩
    exact ⟨leaf, by simp [hsw], Or.inl rfl⟩
  | htH l tree h idx =>
    have h2lt : 2 * idx.val < 2 ^ (htHeight l.val - h.val) := by
      have h1 := idx.isLt
      have : 2 ^ (htHeight l.val - h.val) = 2 * 2 ^ (htHeight l.val - 1 - h.val) := by
        rw [show htHeight l.val - h.val = (htHeight l.val - 1 - h.val) + 1 by omega, pow_succ, Nat.mul_comm]
      omega
    have h0 := hp (.inr (htTreeLabel l tree h.val (2 * idx.val) (by omega) h2lt)) (by simp [parents])
    right
    rcases h with ⟨hv, hlt⟩
    cases hv with
    | zero =>
      simp only [htTreeLabel, Disclosed] at h0
      rcases h0 with ⟨lf', hsw, hEq | hSib⟩
      · exact ⟨lf', hsw, Or.inl (by simp only [Nat.zero_add, pow_one]; omega)⟩
      · have hdiv := congrArg (· / 2) hSib
        rw [siblingIdx_div_two] at hdiv
        exact ⟨lf', hsw, Or.inl (by simp only [Nat.zero_add, pow_one]; omega)⟩
    | succ k =>
      simp only [htTreeLabel, Disclosed] at h0
      rcases h0 with htop | ⟨lf', hsw, hEq | ⟨_, hSib⟩⟩
      · exfalso
        simp only [topRootSite, Site.htH.injEq] at htop
        rcases htop with ⟨rfl, _, hheq, _⟩
        have hkv : k = 7 := by simpa [htHeight] using congrArg Fin.val (eq_of_heq hheq)
        simp [htHeight] at hlt; omega
      · refine ⟨lf', hsw, Or.inl ?_⟩
        rw [pow_succ, ← Nat.div_div_eq_div_mul, hEq]; omega
      · refine ⟨lf', hsw, Or.inl ?_⟩
        have hdiv := congrArg (· / 2) hSib
        rw [siblingIdx_div_two] at hdiv
        dsimp only at hdiv ⊢
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega

theorem honestMsgSite_ne_topRootSite (w : WotsLeaf) : honestMsgSite w ≠ topRootSite := by
  unfold honestMsgSite topRootSite
  split_ifs with h0
  · intro hc; cases hc
  · intro hc
    injection hc with hl
    have : w.l.val - 1 = 3 := congrArg Fin.val hl
    have := w.l.isLt; unfold D_LAYERS at this; omega

theorem not_disclosed_honestMsgSite {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hcons : SignedConsistent sd sw) {w : WotsLeaf} (hnone : sw w = none) :
    ¬ Disclosed sd sw (.inr (honestMsgSite w)) := by
  intro hd
  unfold honestMsgSite at hd
  split_ifs at hd with h0
  · simp only [forestRootSite, Disclosed] at hd
    rcases hd with ⟨gd, hmem, hpos, _⟩
    have his := hcons.ofDigest gd hmem ⟨0, by decide⟩
    have hwEq : wotsLeafOfPos ⟨0, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = w := by
      rcases w with ⟨⟨l, hl⟩, ⟨tr, htr⟩, ⟨lf, hlf⟩⟩
      dsimp only at h0 hpos
      subst h0
      have hlf1024 : lf < 1024 := by simpa [htHeight] using hlf
      have hdiv := htTree_zero_mul_add_leaf gd.pos.toNat
      have hlfLt : htLeaf 0 gd.pos.toNat < 1024 := by simpa [htHeight] using htLeaf_lt 0 gd.pos.toNat
      unfold wotsLeafOfPos
      congr 1
      · apply Fin.ext; dsimp only; omega
      · apply Fin.ext; dsimp only; omega
    rw [hwEq, hnone] at his
    cases his
  · rcases hd with htop | ⟨lf', hsw', _⟩
    · have := honestMsgSite_ne_topRootSite w
      unfold honestMsgSite at this
      rw [dif_neg h0] at this
      exact this htop
    · obtain ⟨gd, hmem, hwEq'⟩ := hcons.toDigest _ hsw'
      have his := hcons.ofDigest gd hmem w.l
      have hwEq : wotsLeafOfPos w.l ⟨gd.pos.toNat, gd.pos.isLt⟩ = w := by
        have htrEq : htTree (w.l.val - 1) gd.pos.toNat =
            w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val := by
          have := congrArg (fun x : WotsLeaf => x.tree.val) hwEq'
          exact this.symm
        have hsucc := htTree_succ_mul_add_leaf (w.l.val - 1) (by have := w.l.isLt; unfold D_LAYERS at *; omega) gd.pos.toNat
        rw [show w.l.val - 1 + 1 = w.l.val by omega, htrEq] at hsucc
        have hlt1 := htLeaf_lt w.l.val gd.pos.toNat
        have hlt2 := w.leaf.isLt
        have hpos2 : 0 < 2 ^ htHeight w.l.val := by positivity
        have htr' : htTree w.l.val gd.pos.toNat = w.tree.val := by
          have hd1 := congrArg (· / 2 ^ htHeight w.l.val) hsucc
          rw [Nat.mul_comm (htTree w.l.val gd.pos.toNat), Nat.mul_comm w.tree.val,
              Nat.mul_add_div hpos2, Nat.div_eq_of_lt hlt1, Nat.add_zero,
              Nat.mul_add_div hpos2, Nat.div_eq_of_lt hlt2, Nat.add_zero] at hd1
          exact hd1
        have hlf' : htLeaf w.l.val gd.pos.toNat = w.leaf.val := by
          have hm1 := congrArg (· % 2 ^ htHeight w.l.val) hsucc
          rw [Nat.mul_comm (htTree w.l.val gd.pos.toNat), Nat.mul_comm w.tree.val,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2] at hm1
          exact hm1
        rcases w with ⟨l, tr, lf⟩
        unfold wotsLeafOfPos
        congr 1
        · exact Fin.ext htr'
        · exact Fin.ext hlf'
      rw [hwEq, hnone] at his
      cases his

private theorem siblingIdx_lt_BGS_T {n : Nat} (hn : n < BGS_T) : siblingIdx n < BGS_T := by
  unfold siblingIdx BGS_T at *; split_ifs <;> omega

private theorem siblingIdx_lt_BGS_O {n : Nat} (hn : n < BGS_O) : siblingIdx n < BGS_O := by
  unfold siblingIdx BGS_O at *; split_ifs <;> omega

/-- All labels disclosed by a single signature `(gd, cws)`. -/
def sigDisclosedLabels (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits) : List Label :=
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  let bgsLayerLabels : List Label := (List.finRange BGS_R).flatMap fun s =>
    let owner := openOwner gd s
    let lf := gd.leaves s
    let cw := bgsUnrank (gd.ranks s)
    let leafChains : List Label := (List.range (bgsCap BGS_L + 1)).filterMap fun st =>
      if hst : st ≤ bgsCap BGS_L ∧ bgsCap BGS_L - (cw ⟨BGS_L, by decide⟩).val ≤ st then
        some (bgsLeafLabel pos s owner lf st hst.1)
      else none
    let leafNodes : List Label :=
      if (cw ⟨5, by decide⟩).val = bgsCap 5 then
        [.inr (.bgsLeaf pos s owner lf),
         .inr (.bgsLeaf pos s owner ⟨siblingIdx lf.val,
           siblingIdx_lt_BGS_T lf.isLt⟩)]
      else [.inr (.bgsLeaf pos s owner lf)]
    let edgeChains : List Label := (List.finRange BGS_L).flatMap fun (d : Fin BGS_L) =>
      let nodeOn := lf.val / 2 ^ (5 - d.val)
      have hon : nodeOn < 2 ^ (d.val + 1) := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show 5 - d.val + (d.val + 1) = BGS_L by have := d.isLt; unfold BGS_L at *; omega]
        exact lf.isLt
      let nodeSib := siblingIdx nodeOn
      have hsib : nodeSib < 2 ^ (d.val + 1) := siblingIdx_lt_pow (by omega) hon
      let onChain : List Label := (List.range (bgsCap d.val + 1)).filterMap fun st =>
        if hst : st ≤ bgsCap d.val then
          some (bgsEdgeLabel pos s owner d ⟨nodeOn, hon⟩ st hst)
        else none
      let sibChain : List Label := (List.range (bgsCap d.val + 1)).filterMap fun st =>
        if hst : st ≤ bgsCap d.val ∧
            bgsCap d.val - (cw ⟨d.val, lt_trans d.isLt (by decide)⟩).val ≤ st then
          some (bgsEdgeLabel pos s owner d ⟨nodeSib, hsib⟩ st hst.1)
        else none
      onChain ++ sibChain
    let rootNodes : List Label :=
      if s.val = 0 then
        [.inr (bgsOwnerRootSite pos s owner),
         .inr (bgsOwnerRootSite pos s ⟨siblingIdx gd.uIdx.val,
           siblingIdx_lt_BGS_O gd.uIdx.isLt⟩)]
      else [.inr (bgsOwnerRootSite pos s owner)]
    leafChains ++ leafNodes ++ edgeChains ++ rootNodes
  let bgsMerkleLabels : List Label := (List.finRange BGS_U).flatMap fun (h : Fin BGS_U) =>
    let idx := gd.uIdx.val / 2 ^ (h.val + 1)
    have hidx : idx < 2 ^ (BGS_U - 1 - h.val) := by
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add, show h.val + 1 + (BGS_U - 1 - h.val) = BGS_U by have := h.isLt; unfold BGS_U at *; omega]
      exact gd.uIdx.isLt
    let main : Label := .inr (.bgsMerkle pos h ⟨idx, hidx⟩)
    if hlt : h.val + 1 < BGS_U then
      [main, .inr (.bgsMerkle pos h ⟨siblingIdx idx, siblingIdx_lt_pow (by omega) hidx⟩)]
    else [main]
  let htLabels : List Label := (List.finRange D_LAYERS).flatMap fun l =>
    let w := wotsLeafOfPos l pos
    let cw := cws l
    let chainLabels : List Label := (List.finRange (htL l.val)).flatMap fun (ci : Fin (htL l.val)) =>
      (List.range (htW l.val)).filterMap fun st =>
        if hst : st ≤ htW l.val - 1 ∧
            htW l.val - 1 - (cw ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)⟩).val ≤ st then
          some (htChainLabel l w.tree w.leaf ci st hst.1)
        else none
    let leafLabels : List Label :=
      [.inr (.htLeaf l w.tree w.leaf),
       .inr (.htLeaf l w.tree ⟨siblingIdx w.leaf.val, siblingIdx_lt_pow (by have := htHeight_pos l.val; omega) w.leaf.isLt⟩)]
    let treeLabels : List Label := (List.finRange (htHeight l.val)).flatMap fun (h : Fin (htHeight l.val)) =>
      let idx := w.leaf.val / 2 ^ (h.val + 1)
      have hidx : idx < 2 ^ (htHeight l.val - 1 - h.val) := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show h.val + 1 + (htHeight l.val - 1 - h.val) = htHeight l.val by omega]
        exact w.leaf.isLt
      let main : Label := .inr (.htH l w.tree h ⟨idx, hidx⟩)
      if hlt : h.val + 1 < htHeight l.val then
        let sib := siblingIdx idx
        have hsib : sib < 2 ^ (htHeight l.val - 1 - h.val) := siblingIdx_lt_pow (by omega) hidx
        [main, .inr (.htH l w.tree h ⟨sib, hsib⟩)]
      else [main]
    chainLabels ++ leafLabels ++ treeLabels
  bgsLayerLabels ++ bgsMerkleLabels ++ htLabels

theorem mem_sigDisclosedLabels_iff {gd : GoodDigest} {cws : Fin D_LAYERS → WotsDigits}
    (u : Label) :
    u ∈ sigDisclosedLabels gd cws ↔
      let pos : Fin (2 ^ H_TOTAL) := gd.pos.toFin
      match u with
      | .inl (.bgs p s own lf) =>
          p = pos ∧ openOwner gd s = own ∧ gd.leaves s = lf ∧
            (bgsUnrank (gd.ranks s) ⟨BGS_L, by decide⟩).val = bgsCap BGS_L
      | .inr (.bgsLeafChain p s own lf step) =>
          p = pos ∧ openOwner gd s = own ∧ gd.leaves s = lf ∧
            bgsCap BGS_L - (bgsUnrank (gd.ranks s) ⟨BGS_L, by decide⟩).val ≤ step.val + 1
      | .inr (.bgsLeaf p s own lf) =>
          p = pos ∧ openOwner gd s = own ∧
            (gd.leaves s = lf ∨
              (siblingIdx (gd.leaves s).val = lf.val ∧
                (bgsUnrank (gd.ranks s) ⟨5, by decide⟩).val = bgsCap 5))
      | .inr (.bgsEdgeChain p s own d nodeIdx step) =>
          p = pos ∧ openOwner gd s = own ∧
            ((gd.leaves s).val / 2 ^ (5 - d.val) = nodeIdx.val ∨
              (siblingIdx ((gd.leaves s).val / 2 ^ (5 - d.val)) = nodeIdx.val ∧
                bgsCap d.val - (bgsUnrank (gd.ranks s) ⟨d.val, lt_trans d.isLt (by decide)⟩).val ≤ step.val + 1))
      | .inr (.bgsNode p s own d nodeIdx) =>
          p = pos ∧
            if d.val = 0 then
              (openOwner gd s = own ∨ (s.val = 0 ∧ siblingIdx gd.uIdx.val = own.val)) ∧
              nodeIdx.val = 0
            else
              openOwner gd s = own ∧
              ((gd.leaves s).val / 2 ^ (BGS_L - d.val) = nodeIdx.val ∨
                (siblingIdx ((gd.leaves s).val / 2 ^ (BGS_L - d.val)) = nodeIdx.val ∧
                  (bgsUnrank (gd.ranks s) ⟨d.val - 1, by have := d.isLt; unfold BGS_L at *; omega⟩).val = bgsCap (d.val - 1)))
      | .inr (.bgsMerkle p h idx) =>
          p = pos ∧
            (gd.uIdx.val / 2 ^ (h.val + 1) = idx.val ∨
              (h.val + 1 < BGS_U ∧ siblingIdx (gd.uIdx.val / 2 ^ (h.val + 1)) = idx.val))
      | .inl (.ht l tr lf ci) =>
          wotsLeafOfPos l pos = ⟨l, tr, lf⟩ ∧
            htW l.val - 1 ≤ (cws l ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)⟩).val
      | .inr (.htF l tr lf ci step) =>
          wotsLeafOfPos l pos = ⟨l, tr, lf⟩ ∧
            htW l.val - 1 - (cws l ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)⟩).val ≤ step.val + 1
      | .inr (.htLeaf l tr lf) =>
          (wotsLeafOfPos l pos).tree = tr ∧
            ((wotsLeafOfPos l pos).leaf.val = lf.val ∨ siblingIdx (wotsLeafOfPos l pos).leaf.val = lf.val)
      | .inr (.htH l tr h idx) =>
          (wotsLeafOfPos l pos).tree = tr ∧
            ((wotsLeafOfPos l pos).leaf.val / 2 ^ (h.val + 1) = idx.val ∨
              (h.val + 1 < htHeight l.val ∧ siblingIdx ((wotsLeafOfPos l pos).leaf.val / 2 ^ (h.val + 1)) = idx.val)) := by
  have hdisjEq : ∀ u0,
      u0 ∈ sigDisclosedLabels gd cws ↔
      u0 ∈ (List.finRange BGS_R).flatMap (fun s =>
        let owner := openOwner gd s
        let lf := gd.leaves s
        let cw := bgsUnrank (gd.ranks s)
        ((List.range (bgsCap BGS_L + 1)).filterMap fun st =>
          if hst : st ≤ bgsCap BGS_L ∧ bgsCap BGS_L - (cw ⟨BGS_L, by decide⟩).val ≤ st then
            some (bgsLeafLabel gd.pos.toFin s owner lf st hst.1)
          else none) ++
        (if (cw ⟨5, by decide⟩).val = bgsCap 5 then
          [.inr (.bgsLeaf gd.pos.toFin s owner lf),
           .inr (.bgsLeaf gd.pos.toFin s owner ⟨siblingIdx lf.val,
             siblingIdx_lt_BGS_T lf.isLt⟩)]
        else [.inr (.bgsLeaf gd.pos.toFin s owner lf)]) ++
        ((List.finRange BGS_L).flatMap fun (d : Fin BGS_L) =>
          let nodeOn := lf.val / 2 ^ (5 - d.val)
          have hon : nodeOn < 2 ^ (d.val + 1) := by
            apply Nat.div_lt_of_lt_mul
            rw [← pow_add, show 5 - d.val + (d.val + 1) = BGS_L by have := d.isLt; unfold BGS_L at *; omega]
            exact lf.isLt
          let nodeSib := siblingIdx nodeOn
          have hsib : nodeSib < 2 ^ (d.val + 1) := siblingIdx_lt_pow (by omega) hon
          ((List.range (bgsCap d.val + 1)).filterMap fun st =>
            if hst : st ≤ bgsCap d.val then
              some (bgsEdgeLabel gd.pos.toFin s owner d ⟨nodeOn, hon⟩ st hst)
            else none) ++
          ((List.range (bgsCap d.val + 1)).filterMap fun st =>
            if hst : st ≤ bgsCap d.val ∧
                bgsCap d.val - (cw ⟨d.val, lt_trans d.isLt (by decide)⟩).val ≤ st then
              some (bgsEdgeLabel gd.pos.toFin s owner d ⟨nodeSib, hsib⟩ st hst.1)
            else none)) ++
        (if s.val = 0 then
          [.inr (bgsOwnerRootSite gd.pos.toFin s owner),
           .inr (bgsOwnerRootSite gd.pos.toFin s ⟨siblingIdx gd.uIdx.val,
             siblingIdx_lt_BGS_O gd.uIdx.isLt⟩)]
        else [.inr (bgsOwnerRootSite gd.pos.toFin s owner)])) ∨
      u0 ∈ (List.finRange BGS_U).flatMap (fun (h : Fin BGS_U) =>
        let idx := gd.uIdx.val / 2 ^ (h.val + 1)
        have hidx : idx < 2 ^ (BGS_U - 1 - h.val) := by
          apply Nat.div_lt_of_lt_mul
          rw [← pow_add, show h.val + 1 + (BGS_U - 1 - h.val) = BGS_U by have := h.isLt; unfold BGS_U at *; omega]
          exact gd.uIdx.isLt
        let main : Label := .inr (.bgsMerkle gd.pos.toFin h ⟨idx, hidx⟩)
        if hlt : h.val + 1 < BGS_U then
          [main, .inr (.bgsMerkle gd.pos.toFin h ⟨siblingIdx idx, siblingIdx_lt_pow (by omega) hidx⟩)]
        else [main]) ∨
      u0 ∈ (List.finRange D_LAYERS).flatMap (fun l =>
        let w := wotsLeafOfPos l gd.pos.toFin
        let cw := cws l
        ((List.finRange (htL l.val)).flatMap fun (ci : Fin (htL l.val)) =>
          (List.range (htW l.val)).filterMap fun st =>
            if hst : st ≤ htW l.val - 1 ∧
                htW l.val - 1 - (cw ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)⟩).val ≤ st then
              some (htChainLabel l w.tree w.leaf ci st hst.1)
            else none) ++
        [.inr (.htLeaf l w.tree w.leaf),
         .inr (.htLeaf l w.tree ⟨siblingIdx w.leaf.val, siblingIdx_lt_pow (by have := htHeight_pos l.val; omega) w.leaf.isLt⟩)] ++
        ((List.finRange (htHeight l.val)).flatMap fun (h : Fin (htHeight l.val)) =>
          let idx := w.leaf.val / 2 ^ (h.val + 1)
          have hidx : idx < 2 ^ (htHeight l.val - 1 - h.val) := by
            apply Nat.div_lt_of_lt_mul
            rw [← pow_add, show h.val + 1 + (htHeight l.val - 1 - h.val) = htHeight l.val by omega]
            exact w.leaf.isLt
          let main : Label := .inr (.htH l w.tree h ⟨idx, hidx⟩)
          if hlt : h.val + 1 < htHeight l.val then
            [main, .inr (.htH l w.tree h ⟨siblingIdx idx, siblingIdx_lt_pow (by omega) hidx⟩)]
          else [main])) := by
    intro u0; unfold sigDisclosedLabels; simp only [List.mem_append, or_assoc]; exact Iff.rfl
  rw [hdisjEq u]
  have hcap5 : ∀ x : Nat, x ≤ bgsCap 5 → (x = bgsCap 5 ↔ bgsCap 5 - x ≤ 0) := fun x _ => by
    have : bgsCap 5 = 4 := rfl; omega
  have hcap6 : ∀ x : Nat, x ≤ bgsCap BGS_L → (x = bgsCap BGS_L ↔ bgsCap BGS_L - x ≤ 0) := fun x _ => by
    have : bgsCap BGS_L = 5 := rfl; omega
  have hcapD : ∀ (d : Fin BGS_L) (x : Nat), x ≤ bgsCap d.val →
      (x = bgsCap d.val ↔ bgsCap d.val - x ≤ 0) := fun d x _ => by omega
  rcases u with (⟨p, s, own, lf⟩ | ⟨l, tr, lf, ci⟩) |
    (⟨p, s, own, lf, step⟩ | ⟨p, s, own, lf⟩ | ⟨p, s, own, d, nodeIdx, step⟩ |
     ⟨p, s, own, d, nodeIdx⟩ | ⟨p, h, idx⟩ | ⟨l, tr, lf, ci, step⟩ | ⟨l, tr, lf⟩ | ⟨l, tr, h, idx⟩)
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_filterMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨s', ((⟨st, hstLt, hEq⟩ | hLf) | ⟨d', hE⟩) | hRt⟩ | ⟨h', hM⟩ | ⟨l', hHt⟩)
      · split_ifs at hEq with hc
        cases st with
        | zero =>
          simp only [Option.some.injEq, bgsLeafLabel, Sum.inl.injEq, Seed.bgs.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨rfl, rfl, rfl, (hcap6 _ (Codebook.bgsUnrank_cap _ _)).mpr hc.2⟩
        | succ k => simp [bgsLeafLabel] at hEq
      · split_ifs at hLf <;> simp at hLf
      · rcases hE with ⟨st, _, hEq⟩ | ⟨st, _, hEq⟩ <;> split_ifs at hEq <;>
        · cases st <;> simp [bgsEdgeLabel] at hEq
          split_ifs at hEq
      · split_ifs at hRt <;> simp at hRt
      · split_ifs at hM <;> simp at hM
      · rcases hHt with (⟨ci', st, _, hEq⟩ | hLf) | ⟨_, hT⟩
        · split_ifs at hEq; cases st <;> simp [htChainLabel] at hEq
        · simp at hLf
        · split_ifs at hT <;> simp at hT
    · rintro ⟨rfl, rfl, rfl, hcap⟩
      left; refine ⟨s, Or.inl (Or.inl (Or.inl ⟨0, Nat.zero_lt_succ _, ?_⟩))⟩
      have hle : bgsCap BGS_L - (bgsUnrank (gd.ranks s) ⟨BGS_L, by decide⟩).val ≤ 0 :=
        (hcap6 _ (Codebook.bgsUnrank_cap _ _)).mp hcap
      simp [bgsLeafLabel, hle]
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_filterMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨s', ((⟨st, _, hEq⟩ | hLf) | ⟨d', hE⟩) | hRt⟩ | ⟨h', hM⟩ | ⟨l', hHt⟩)
      · split_ifs at hEq; cases st <;> simp [bgsLeafLabel] at hEq
      · split_ifs at hLf <;> simp at hLf
      · rcases hE with ⟨st, _, hEq⟩ | ⟨st, _, hEq⟩ <;> split_ifs at hEq <;>
        · cases st <;> simp [bgsEdgeLabel] at hEq
          split_ifs at hEq
      · split_ifs at hRt <;> simp at hRt
      · split_ifs at hM <;> simp at hM
      · rcases hHt with (⟨ci', st, _, hEq⟩ | hLf) | ⟨h', hT⟩
        · split_ifs at hEq with hc
          cases st with
          | zero =>
            simp only [Option.some.injEq, htChainLabel, Sum.inl.injEq, Seed.ht.injEq] at hEq
            rcases hEq with ⟨rfl, htr, hlf, rfl⟩
            have htr' := eq_of_heq htr; have hlf' := eq_of_heq hlf
            refine ⟨by subst htr' hlf'; rfl, by omega⟩
          | succ k => simp [htChainLabel] at hEq
        · simp at hLf
        · split_ifs at hT <;> simp at hT
    · rintro ⟨hw, h63⟩
      right; right
      refine ⟨l, Or.inl (Or.inl ⟨ci, 0, by have := Codebook.htW_pos l.val; omega, ?_⟩)⟩
      have htr : (wotsLeafOfPos l gd.pos.toFin).tree = tr :=
        Fin.ext (by simpa using congrArg (fun x : WotsLeaf => x.tree.val) hw)
      have hlf : (wotsLeafOfPos l gd.pos.toFin).leaf = lf :=
        Fin.ext (by simpa using congrArg (fun x : WotsLeaf => x.leaf.val) hw)
      simp only [htChainLabel, htr, hlf, Nat.zero_le, true_and,
        dif_pos (by omega : htW l.val - 1 - (cws l ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)⟩).val ≤ 0)]
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_filterMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨s', ((⟨st, _, hEq⟩ | hLf) | ⟨d', hE⟩) | hRt⟩ | ⟨h', hM⟩ | ⟨l', hHt⟩)
      · split_ifs at hEq with hc
        cases st with
        | zero => simp [bgsLeafLabel] at hEq
        | succ k =>
          simp only [Option.some.injEq, bgsLeafLabel, Sum.inr.injEq, Site.bgsLeafChain.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, rfl, rfl, hst⟩
          have : step.val = k := (congrArg Fin.val hst).symm
          exact ⟨rfl, rfl, rfl, by omega⟩
      · split_ifs at hLf <;> simp at hLf
      · rcases hE with ⟨st, _, hEq⟩ | ⟨st, _, hEq⟩ <;> split_ifs at hEq <;>
        · cases st <;> simp [bgsEdgeLabel] at hEq
          split_ifs at hEq <;> cases hEq
      · split_ifs at hRt <;> simp [bgsOwnerRootSite] at hRt
      · split_ifs at hM <;> simp at hM
      · rcases hHt with (⟨ci', st, _, hEq⟩ | hLf) | ⟨h', hT⟩
        · split_ifs at hEq; cases st <;> simp [htChainLabel] at hEq
        · simp at hLf
        · split_ifs at hT <;> simp at hT
    · rintro ⟨rfl, rfl, rfl, hle⟩
      left; refine ⟨s, Or.inl (Or.inl (Or.inl ⟨step.val + 1, by have := step.isLt; omega, ?_⟩))⟩
      simp [bgsLeafLabel, show step.val + 1 ≤ bgsCap BGS_L by omega, hle]
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_filterMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨s', ((⟨st, _, hEq⟩ | hLf) | ⟨d', hE⟩) | hRt⟩ | ⟨h', hM⟩ | ⟨l', hHt⟩)
      · split_ifs at hEq; cases st <;> simp [bgsLeafLabel] at hEq
      · split_ifs at hLf with hcw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hLf
        · rcases hLf with h1 | h2
          · simp only [Sum.inr.injEq, Site.bgsLeaf.injEq] at h1
            rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, Or.inl rfl⟩
          · simp only [Sum.inr.injEq, Site.bgsLeaf.injEq] at h2
            rcases h2 with ⟨rfl, rfl, rfl, hlf⟩
            exact ⟨rfl, rfl, Or.inr ⟨(congrArg Fin.val hlf).symm, hcw⟩⟩
        · simp only [Sum.inr.injEq, Site.bgsLeaf.injEq] at hLf
          rcases hLf with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, Or.inl rfl⟩
      · rcases hE with ⟨st, _, hEq⟩ | ⟨st, _, hEq⟩
        · split_ifs at hEq
          cases st with
          | zero =>
            simp only [bgsEdgeLabel] at hEq
            split_ifs at hEq with hd5
            · simp only [Option.some.injEq, Sum.inr.injEq, Site.bgsLeaf.injEq] at hEq
              rcases hEq with ⟨rfl, rfl, rfl, hlf⟩
              exact ⟨rfl, rfl, Or.inl (Fin.ext (by
                have := congrArg Fin.val hlf
                simp [hd5] at this; exact this))⟩
            · cases hEq
          | succ k => simp [bgsEdgeLabel] at hEq
        · split_ifs at hEq with hc
          cases st with
          | zero =>
            simp only [bgsEdgeLabel] at hEq
            split_ifs at hEq with hd5
            · simp only [Option.some.injEq, Sum.inr.injEq, Site.bgsLeaf.injEq] at hEq
              rcases hEq with ⟨rfl, rfl, rfl, hlf⟩
              have hsib : siblingIdx (gd.leaves s').val = lf.val := by
                have := congrArg Fin.val hlf; simp [hd5] at this; exact this
              have hcap : (bgsUnrank (gd.ranks s') ⟨5, by decide⟩).val = bgsCap 5 := by
                have hc0 := hc.2; simp only [hd5] at hc0
                exact (hcap5 _ (Codebook.bgsUnrank_cap _ _)).mpr hc0
              exact ⟨rfl, rfl, Or.inr ⟨hsib, hcap⟩⟩
            · cases hEq
          | succ k => simp [bgsEdgeLabel] at hEq
      · split_ifs at hRt <;> simp [bgsOwnerRootSite] at hRt
      · split_ifs at hM <;> simp at hM
      · rcases hHt with (⟨ci', st, _, hEq⟩ | hLf) | ⟨h', hT⟩
        · split_ifs at hEq; cases st <;> simp [htChainLabel] at hEq
        · simp at hLf
        · split_ifs at hT <;> simp at hT
    · rintro ⟨rfl, rfl, hEq | ⟨hsib, hcap⟩⟩
      · left; refine ⟨s, Or.inl (Or.inl (Or.inr ?_))⟩
        split_ifs <;> simp [hEq]
      · left; refine ⟨s, Or.inl (Or.inl (Or.inr ?_))⟩
        obtain rfl : lf = ⟨siblingIdx (gd.leaves s).val, siblingIdx_lt_BGS_T (gd.leaves s).isLt⟩ := Fin.ext hsib.symm
        split_ifs
        simp
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_filterMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨s', ((⟨st, _, hEq⟩ | hLf) | ⟨d', hE⟩) | hRt⟩ | ⟨h', hM⟩ | ⟨l', hHt⟩)
      · split_ifs at hEq; cases st <;> simp [bgsLeafLabel] at hEq
      · split_ifs at hLf <;> simp at hLf
      · rcases hE with ⟨st, _, hEq⟩ | ⟨st, _, hEq⟩
        · split_ifs at hEq
          cases st with
          | zero => simp [bgsEdgeLabel] at hEq; split_ifs at hEq <;> cases hEq
          | succ k =>
            simp only [Option.some.injEq, bgsEdgeLabel, Sum.inr.injEq, Site.bgsEdgeChain.injEq] at hEq
            rcases hEq with ⟨rfl, rfl, rfl, rfl, hni, hst⟩
            have hni' := congrArg Fin.val (eq_of_heq hni)
            exact ⟨rfl, rfl, Or.inl hni'⟩
        · split_ifs at hEq with hc
          cases st with
          | zero => simp [bgsEdgeLabel] at hEq; split_ifs at hEq <;> cases hEq
          | succ k =>
            simp only [Option.some.injEq, bgsEdgeLabel, Sum.inr.injEq, Site.bgsEdgeChain.injEq] at hEq
            rcases hEq with ⟨rfl, rfl, rfl, rfl, hni, hst⟩
            have hni' := congrArg Fin.val (eq_of_heq hni)
            have hst' : k = step.val := congrArg Fin.val (eq_of_heq hst)
            exact ⟨rfl, rfl, Or.inr ⟨hni', by omega⟩⟩
      · split_ifs at hRt <;> simp [bgsOwnerRootSite] at hRt
      · split_ifs at hM <;> simp at hM
      · rcases hHt with (⟨ci', st, _, hEq⟩ | hLf) | ⟨h', hT⟩
        · split_ifs at hEq; cases st <;> simp [htChainLabel] at hEq
        · simp at hLf
        · split_ifs at hT <;> simp at hT
    · rintro ⟨rfl, rfl, hOn | ⟨hSib, hle⟩⟩
      · left; refine ⟨s, Or.inl (Or.inr ⟨d, Or.inl ⟨step.val + 1, by have := step.isLt; omega, ?_⟩⟩)⟩
        have hfe : (⟨(gd.leaves s).val / 2 ^ (5 - d.val), by rw [hOn]; exact nodeIdx.isLt⟩ : Fin (2 ^ (d.val + 1))) = nodeIdx := Fin.ext hOn
        simp [bgsEdgeLabel, show step.val + 1 ≤ bgsCap d.val by omega, hfe]
      · left; refine ⟨s, Or.inl (Or.inr ⟨d, Or.inr ⟨step.val + 1, by have := step.isLt; omega, ?_⟩⟩)⟩
        have hfe : (⟨siblingIdx ((gd.leaves s).val / 2 ^ (5 - d.val)), by rw [hSib]; exact nodeIdx.isLt⟩ : Fin (2 ^ (d.val + 1))) = nodeIdx := Fin.ext hSib
        simp [bgsEdgeLabel, show step.val + 1 ≤ bgsCap d.val by omega, hle, hfe]
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_filterMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨s', ((⟨st, _, hEq⟩ | hLf) | ⟨d', hE⟩) | hRt⟩ | ⟨h', hM⟩ | ⟨l', hHt⟩)
      · split_ifs at hEq; cases st <;> simp [bgsLeafLabel] at hEq
      · split_ifs at hLf <;> simp at hLf
      · rcases hE with ⟨st, _, hEq⟩ | ⟨st, _, hEq⟩
        · split_ifs at hEq
          cases st with
          | zero =>
            simp only [bgsEdgeLabel] at hEq
            split_ifs at hEq with hd5
            · cases hEq
            · simp only [Option.some.injEq, Sum.inr.injEq, Site.bgsNode.injEq] at hEq
              rcases hEq with ⟨rfl, rfl, rfl, hdEq, hni⟩
              have hdV : d.val = d'.val + 1 := (congrArg Fin.val hdEq).symm
              have hne0 : d.val ≠ 0 := by omega
              have hni' : (gd.leaves s').val / 2 ^ (5 - d'.val) = nodeIdx.val := by cases hdEq; exact congrArg Fin.val (eq_of_heq hni)
              refine ⟨rfl, ?_⟩
              rw [if_neg hne0]
              refine ⟨rfl, Or.inl ?_⟩
              rw [show BGS_L - d.val = 5 - d'.val by unfold BGS_L; omega]
              exact hni'
          | succ k => simp [bgsEdgeLabel] at hEq
        · split_ifs at hEq with hc
          cases st with
          | zero =>
            simp only [bgsEdgeLabel] at hEq
            split_ifs at hEq with hd5
            · cases hEq
            · simp only [Option.some.injEq, Sum.inr.injEq, Site.bgsNode.injEq] at hEq
              rcases hEq with ⟨rfl, rfl, rfl, hdEq, hni⟩
              have hdV : d.val = d'.val + 1 := (congrArg Fin.val hdEq).symm
              have hne0 : d.val ≠ 0 := by omega
              have hni' : siblingIdx ((gd.leaves s').val / 2 ^ (5 - d'.val)) = nodeIdx.val := by cases hdEq; exact congrArg Fin.val (eq_of_heq hni)
              refine ⟨rfl, ?_⟩
              rw [if_neg hne0]
              refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
              · rw [show BGS_L - d.val = 5 - d'.val by unfold BGS_L; omega]
                exact hni'
              · have hsub : (⟨d.val - 1, by have := d.isLt; unfold BGS_L at *; omega⟩ : Fin 7) =
                    ⟨d'.val, lt_trans d'.isLt (by decide)⟩ := Fin.ext (by dsimp only; omega)
                rw [hsub, show d.val - 1 = d'.val by omega]
                exact (hcapD d' _ (Codebook.bgsUnrank_cap (gd.ranks s') ⟨d'.val, lt_trans d'.isLt (by decide)⟩)).mpr hc.2
          | succ k => simp [bgsEdgeLabel] at hEq
      · split_ifs at hRt with hs0 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hRt
        · rcases hRt with h1 | h2
          · simp only [bgsOwnerRootSite, Sum.inr.injEq, Site.bgsNode.injEq] at h1
            rcases h1 with ⟨rfl, rfl, rfl, rfl, _⟩
            exact ⟨rfl, by simp⟩
          · simp only [bgsOwnerRootSite, Sum.inr.injEq, Site.bgsNode.injEq] at h2
            rcases h2 with ⟨rfl, rfl, hown, rfl, _⟩
            exact ⟨rfl, by simp [hs0, hown]⟩
        · simp only [bgsOwnerRootSite, Sum.inr.injEq, Site.bgsNode.injEq] at hRt
          rcases hRt with ⟨rfl, rfl, rfl, rfl, _⟩
          exact ⟨rfl, by simp⟩
      · split_ifs at hM <;> simp at hM
      · rcases hHt with (⟨ci', st, _, hEq⟩ | hLf) | ⟨h', hT⟩
        · split_ifs at hEq; cases st <;> simp [htChainLabel] at hEq
        · simp at hLf
        · split_ifs at hT <;> simp at hT
    · rintro ⟨rfl, hcond⟩
      by_cases h0 : d.val = 0
      · rw [if_pos h0] at hcond
        rcases hcond with ⟨hown | ⟨hs0, hsib⟩, hni0⟩
        · left; refine ⟨s, Or.inr ?_⟩
          have hd0 : d = ⟨0, by decide⟩ := Fin.ext h0
          have hni : nodeIdx = ⟨0, by simp [h0]⟩ := Fin.ext hni0
          subst hd0; subst hni; subst hown
          split_ifs <;> simp [bgsOwnerRootSite]
        · left; refine ⟨s, Or.inr ?_⟩
          have hd0 : d = ⟨0, by decide⟩ := Fin.ext h0
          have hni : nodeIdx = ⟨0, by simp [h0]⟩ := Fin.ext hni0
          subst hd0; subst hni
          obtain rfl : own = ⟨siblingIdx gd.uIdx.val, siblingIdx_lt_BGS_O gd.uIdx.isLt⟩ := Fin.ext hsib.symm
          simp [hs0, bgsOwnerRootSite]
      · rw [if_neg h0] at hcond
        obtain ⟨_ | k, hk⟩ := d
        · exact absurd rfl h0
        obtain ⟨ni, hni⟩ := nodeIdx
        have hk5 : k ≠ 5 := by unfold BGS_L at hk; omega
        have hkL : k < BGS_L := by unfold BGS_L at hk ⊢; omega
        rcases hcond with ⟨rfl, hOn | ⟨hSib, hcap⟩⟩
        · left; refine ⟨s, Or.inl (Or.inr ⟨⟨k, hkL⟩, Or.inl ⟨0, Nat.zero_lt_succ _, ?_⟩⟩)⟩
          rw [show BGS_L - (k + 1) = 5 - k by unfold BGS_L; omega] at hOn
          subst hOn
          simp [bgsEdgeLabel, hk5]
        · have hle0 : bgsCap k - (bgsUnrank (gd.ranks s) ⟨k, lt_trans hkL (by decide)⟩).val ≤ 0 := by
            simp only [Nat.add_sub_cancel] at hcap; omega
          left; refine ⟨s, Or.inl (Or.inr ⟨⟨k, hkL⟩, Or.inr ⟨0, Nat.zero_lt_succ _, ?_⟩⟩)⟩
          rw [show BGS_L - (k + 1) = 5 - k by unfold BGS_L; omega] at hSib
          subst hSib
          simp [bgsEdgeLabel, hk5, hle0]
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_filterMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨s', ((⟨st, _, hEq⟩ | hLf) | ⟨d', hE⟩) | hRt⟩ | ⟨h', hM⟩ | ⟨l', hHt⟩)
      · split_ifs at hEq; cases st <;> simp [bgsLeafLabel] at hEq
      · split_ifs at hLf <;> simp at hLf
      · rcases hE with ⟨st, _, hEq⟩ | ⟨st, _, hEq⟩ <;> split_ifs at hEq <;>
        · cases st <;> simp [bgsEdgeLabel] at hEq
          split_ifs at hEq <;> cases hEq
      · split_ifs at hRt <;> simp [bgsOwnerRootSite] at hRt
      · split_ifs at hM with hlt <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        · rcases hM with h1 | h2
          · simp only [Sum.inr.injEq, Site.bgsMerkle.injEq] at h1
            rcases h1 with ⟨rfl, rfl, hidx⟩
            exact ⟨rfl, Or.inl (congrArg Fin.val (eq_of_heq hidx)).symm⟩
          · simp only [Sum.inr.injEq, Site.bgsMerkle.injEq] at h2
            rcases h2 with ⟨rfl, rfl, hidx⟩
            exact ⟨rfl, Or.inr ⟨hlt, (congrArg Fin.val (eq_of_heq hidx)).symm⟩⟩
        · simp only [Sum.inr.injEq, Site.bgsMerkle.injEq] at hM
          rcases hM with ⟨rfl, rfl, hidx⟩
          exact ⟨rfl, Or.inl (congrArg Fin.val (eq_of_heq hidx)).symm⟩
      · rcases hHt with (⟨ci', st, _, hEq⟩ | hLf) | ⟨h', hT⟩
        · split_ifs at hEq; cases st <;> simp [htChainLabel] at hEq
        · simp at hLf
        · split_ifs at hT <;> simp at hT
    · rintro ⟨rfl, hEq | ⟨hlt, hSib⟩⟩
      · right; left; refine ⟨h, ?_⟩
        have hfeq : idx = ⟨gd.uIdx.val / 2 ^ (h.val + 1), by
            apply Nat.div_lt_of_lt_mul
            rw [← pow_add, show h.val + 1 + (BGS_U - 1 - h.val) = BGS_U by have := h.isLt; unfold BGS_U at *; omega]
            exact gd.uIdx.isLt⟩ := Fin.ext hEq.symm
        rw [hfeq]; split_ifs <;> simp
      · right; left; refine ⟨h, ?_⟩
        rw [dif_pos hlt]; simp [Fin.ext_iff, hSib]
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_filterMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨s', ((⟨st, _, hEq⟩ | hLf) | ⟨d', hE⟩) | hRt⟩ | ⟨h', hM⟩ | ⟨l', hHt⟩)
      · split_ifs at hEq; cases st <;> simp [bgsLeafLabel] at hEq
      · split_ifs at hLf <;> simp at hLf
      · rcases hE with ⟨st, _, hEq⟩ | ⟨st, _, hEq⟩ <;> split_ifs at hEq <;>
        · cases st <;> simp [bgsEdgeLabel] at hEq
          split_ifs at hEq <;> cases hEq
      · split_ifs at hRt <;> simp [bgsOwnerRootSite] at hRt
      · split_ifs at hM <;> simp at hM
      · rcases hHt with (⟨ci', st, _, hEq⟩ | hLf) | ⟨h', hT⟩
        · split_ifs at hEq with hc
          cases st with
          | zero => simp [htChainLabel] at hEq
          | succ k =>
            simp only [Option.some.injEq, htChainLabel, Sum.inr.injEq, Site.htF.injEq] at hEq
            rcases hEq with ⟨rfl, htr, hlf, rfl, hst⟩
            have htr' := eq_of_heq htr; have hlf' := eq_of_heq hlf
            have hstV : step.val = k := (congrArg Fin.val (eq_of_heq hst)).symm
            refine ⟨by subst htr' hlf'; rfl, by omega⟩
        · simp at hLf
        · split_ifs at hT <;> simp at hT
    · rintro ⟨hw, hle⟩
      have := Codebook.htW_pos l.val
      right; right
      refine ⟨l, Or.inl (Or.inl ⟨ci, step.val + 1, by omega, ?_⟩)⟩
      have htr : (wotsLeafOfPos l gd.pos.toFin).tree = tr :=
        Fin.ext (by simpa using congrArg (fun x : WotsLeaf => x.tree.val) hw)
      have hlf : (wotsLeafOfPos l gd.pos.toFin).leaf = lf :=
        Fin.ext (by simpa using congrArg (fun x : WotsLeaf => x.leaf.val) hw)
      simp only [htChainLabel, htr, hlf, Fin.eta]
      rw [dif_pos ⟨by omega, hle⟩]
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_filterMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨s', ((⟨st, _, hEq⟩ | hLf) | ⟨d', hE⟩) | hRt⟩ | ⟨h', hM⟩ | ⟨l', hHt⟩)
      · split_ifs at hEq; cases st <;> simp [bgsLeafLabel] at hEq
      · split_ifs at hLf <;> simp at hLf
      · rcases hE with ⟨st, _, hEq⟩ | ⟨st, _, hEq⟩ <;> split_ifs at hEq <;>
        · cases st <;> simp [bgsEdgeLabel] at hEq
          split_ifs at hEq <;> cases hEq
      · split_ifs at hRt <;> simp [bgsOwnerRootSite] at hRt
      · split_ifs at hM <;> simp at hM
      · rcases hHt with (⟨ci', st, _, hEq⟩ | hLf) | ⟨h', hT⟩
        · split_ifs at hEq; cases st <;> simp [htChainLabel] at hEq
        · rcases hLf with h1 | h2
          · simp only [Sum.inr.injEq, Site.htLeaf.injEq] at h1
            rcases h1 with ⟨rfl, htr, hlf⟩
            exact ⟨(eq_of_heq htr).symm, Or.inl (congrArg Fin.val (eq_of_heq hlf).symm)⟩
          · simp only [Sum.inr.injEq, Site.htLeaf.injEq] at h2
            rcases h2 with ⟨rfl, htr, hlf⟩
            exact ⟨(eq_of_heq htr).symm, Or.inr (congrArg Fin.val (eq_of_heq hlf).symm)⟩
        · split_ifs at hT <;> simp at hT
    · rintro ⟨htr, hEq | hSib⟩
      · right; right; refine ⟨l, Or.inl (Or.inr (Or.inl ?_))⟩
        congr 1; simp only [Site.htLeaf.injEq]; exact ⟨trivial, heq_of_eq htr.symm, heq_of_eq (Fin.ext hEq.symm)⟩
      · right; right; refine ⟨l, Or.inl (Or.inr (Or.inr ?_))⟩
        congr 1; simp only [Site.htLeaf.injEq]; exact ⟨trivial, heq_of_eq htr.symm, heq_of_eq (Fin.ext hSib.symm)⟩
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_filterMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨s', ((⟨st, _, hEq⟩ | hLf) | ⟨d', hE⟩) | hRt⟩ | ⟨h', hM⟩ | ⟨l', hHt⟩)
      · split_ifs at hEq; cases st <;> simp [bgsLeafLabel] at hEq
      · split_ifs at hLf <;> simp at hLf
      · rcases hE with ⟨st, _, hEq⟩ | ⟨st, _, hEq⟩ <;> split_ifs at hEq <;>
        · cases st <;> simp [bgsEdgeLabel] at hEq
          split_ifs at hEq <;> cases hEq
      · split_ifs at hRt <;> simp [bgsOwnerRootSite] at hRt
      · split_ifs at hM <;> simp at hM
      · rcases hHt with (⟨ci', st, _, hEq⟩ | hLf) | ⟨h', hT⟩
        · split_ifs at hEq; cases st <;> simp [htChainLabel] at hEq
        · simp at hLf
        · split_ifs at hT with hlt <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
          · rcases hT with h1 | h2
            · simp only [Sum.inr.injEq, Site.htH.injEq] at h1
              rcases h1 with ⟨rfl, htr, hh, hidx⟩
              have htr' := eq_of_heq htr; have hh' := eq_of_heq hh; subst hh'
              exact ⟨htr'.symm, Or.inl (congrArg Fin.val (eq_of_heq hidx)).symm⟩
            · simp only [Sum.inr.injEq, Site.htH.injEq] at h2
              rcases h2 with ⟨rfl, htr, hh, hidx⟩
              have htr' := eq_of_heq htr; have hh' := eq_of_heq hh; subst hh'
              exact ⟨htr'.symm, Or.inr ⟨hlt, (congrArg Fin.val (eq_of_heq hidx)).symm⟩⟩
          · simp only [Sum.inr.injEq, Site.htH.injEq] at hT
            rcases hT with ⟨rfl, htr, hh, hidx⟩
            have htr' := eq_of_heq htr; have hh' := eq_of_heq hh; subst hh'
            exact ⟨htr'.symm, Or.inl (congrArg Fin.val (eq_of_heq hidx)).symm⟩
    · rintro ⟨htr, hIdx⟩
      right; right; refine ⟨l, Or.inr ⟨h, ?_⟩⟩
      rcases hIdx with hEq | ⟨hlt, hSib⟩
      · have hfeq : idx = ⟨(wotsLeafOfPos l gd.pos.toFin).leaf.val / 2 ^ (h.val + 1), by
            apply Nat.div_lt_of_lt_mul
            rw [← pow_add, show h.val + 1 + (htHeight l.val - 1 - h.val) = htHeight l.val by omega]
            exact (wotsLeafOfPos l gd.pos.toFin).leaf.isLt⟩ := Fin.ext hEq.symm
        rw [hfeq]; split_ifs <;> simp [htr]
      · rw [dif_pos hlt]
        simp [Fin.ext_iff, hSib, htr]

/-- Queries touched along a fixed-oracle evaluation of an `OracleComp HashSpec` program. -/
def queriedOn {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p

theorem evalWithAnswerFn_congr_queriedOn {α : Type} {h1 h2 : Hash} (p : OracleComp HashSpec α)
    (hag : ∀ q ∈ queriedOn h1 p, h1 q = h2 q) :
    evalWithAnswerFn h1 p = evalWithAnswerFn h2 p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    have hq : h1 q = h2 q := hag q (List.mem_cons_self ..)
    change evalWithAnswerFn h1 (k (h1 q)) = evalWithAnswerFn h2 (k (h2 q))
    rw [← hq]
    exact ih (h1 q) (fun q' hq' => hag q' (List.mem_cons_of_mem q hq'))

private theorem decodeWots_zero (l : Nat) : decodeWots l (0#256) = none := by
  unfold decodeWots
  have hsum : wotsSum (extractWotsDigit l (0#256)) = 0 := by
    unfold wotsSum extractWotsDigit wotsDigitNat
    apply Finset.sum_eq_zero; intro i _
    split_ifs <;> simp
  have hv : htV l ≠ 0 := by rcases l with _ | _ | _ | _ | n <;> simp [htV]
  simp [hsum, hv.symm]

private theorem xor_one_ne_self_node (nd : Node) : nd ^^^ 1#129 ≠ nd ∧ nodeLo (nd ^^^ 1#129) ≠ nodeLo nd := by
  have hb0 : (nd ^^^ 1#129).getLsbD 0 = !(nd.getLsbD 0) := by simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun x : Node => x.getLsbD 0) h
    rw [hb0] at this; simp at this
  · have := congrArg (fun x : BitVec 128 => x.getLsbD 0) h
    simp only [nodeLo, BitVec.getLsbD_extractLsb', show (0 : Nat) < 128 by decide, decide_true,
      Bool.true_and, Nat.zero_add] at this
    rw [hb0] at this; simp at this

private theorem siblingIdx_eq_xor_one (n : Nat) : siblingIdx n = n ^^^ 1 := by
  unfold siblingIdx
  apply Nat.eq_of_testBit_eq; intro k
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · rw [if_pos hm, Nat.testBit_xor]
    have h0 : n.testBit 0 = false := by simp [Nat.testBit_zero, hm]
    cases k with
    | zero => simp [h0, Nat.testBit_zero, show (n + 1) % 2 = 1 by omega]
    | succ k' =>
      have hn1 : (1 : Nat).testBit (k' + 1) = false := by rw [Nat.testBit_succ]; simp
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [hn1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, hdiv]
  · rw [if_neg (by omega), Nat.testBit_xor]
    have h0 : n.testBit 0 = true := by simp [Nat.testBit_zero, hm]
    cases k with
    | zero => simp [h0, Nat.testBit_zero, show (n - 1) % 2 = 0 by omega]
    | succ k' =>
      have hn1 : (1 : Nat).testBit (k' + 1) = false := by rw [Nat.testBit_succ]; simp
      have hdiv : (n - 1) / 2 = n / 2 := by omega
      rw [hn1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, hdiv]

theorem bgsDigestCovered_occ_of_circuit {sd : List GoodDigest} {gd : GoodDigest}
    (hcov : Circuit.bgsDigestCovered sd gd) : BgsOccupancy.bgsDigestCovered sd gd := by
  intro s
  obtain ⟨hL, hE⟩ := hcov s
  refine BgsOccupancy.bgsLayerCovered_of_leaf_and_edges sd gd s ?_ ?_
  · rcases hL with ⟨d', hd', hp, ho, hl, hle⟩
    exact ⟨d', hd', hp, ho, hl, by omega⟩
  · intro j
    rcases hE ⟨j.val, j.isLt⟩ with ⟨d', hd', hp, ho, hsib | ⟨heq, hle⟩⟩
    · refine ⟨d', hd', hp, ho, Or.inl ?_⟩
      rwa [← siblingIdx_eq_xor_one]
    · refine ⟨d', hd', hp, ho, Or.inr ⟨heq, ?_⟩⟩
      dsimp only at hle
      have hfin : (⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩ : Fin 7) = ⟨j.val, by omega⟩ := rfl
      rw [hfin] at hle
      omega

/-- Deterministic forgery collapse: if `h_real` satisfies `AgreesOnCircuit` and every query made
    by `verifyIdeal` satisfies the local binding invariants, then any accepting signature is an
    exact replay of a logged honest signature. -/
theorem no_forgery_when_good {h_real : Hash} {sk : SecretKey} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {log : SigningLog bgs4Sizes} {msg : Message} {sig : Bytes S_BYTES}
    (hag : AgreesOnCircuit h_real (skSeedOf sk) v)
    (hcons : SignedConsistent sd sw)
    (hswReal : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) →
      evalWithAnswerFn h_real
        (searchLoop (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
          (decodeWots w.l.val) (htMaxCtr w.l.val) 0) = some (ctr0, cw0))
    (hver : evalWithAnswerFn h_real (verifyIdeal (msg, nodeLo (v.nv topRootSite), sig)) = some ())
    (Q_ver : Query → Prop)
    (hQver : ∀ q ∈ queriedOn h_real (verifyIdeal (msg, nodeLo (v.nv topRootSite), sig)), Q_ver q)
    (hCirc : ∀ q s xs, Q_ver q → frame q = some (s, xs) →
      matchesSite v s (nz (siteNarrow s) (ansNode (h_real q))) →
      xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u)
    (hWots : ∀ q w c nd ctr0 cw0, Q_ver q → wotsFrame q = some (w, c, nd) →
      sw w = some (ctr0, cw0) → decodeWots w.l.val (h_real q) = some cw0 →
      c = ctr0 % 2 ^ 24 ∧ nd = v.nv (honestMsgSite w))
    (hMsg : ∀ q c r m gd, Q_ver q → hMsgFrame q = some (c, r, m) →
      decodeHMsg (h_real q) = some gd → BgsOccupancy.bgsDigestCovered sd gd →
      ∃ sig', log.Contains m sig' ∧ evalWithAnswerFn h_real (signIdeal (sk, m)) = some sig' ∧
        r = (h_real (wirePrfMsg (skPrfOf sk) m)).extractLsb' 0 128 ∧
        (∃ gd', evalWithAnswerFn h_real (searchLoop (fun k => wireHMsg k r m) decodeHMsg M_FTS 0) = some (c, gd'))) :
    log.Contains msg sig := by
  classical
  let h_ver : Hash := fun q =>
    if Q_ver q then h_real q
    else match frame q with
      | some (s, _) => combineSiteAns (v.nv s ^^^ 1#129) 0
      | none => 0#256
  have hcongr : evalWithAnswerFn h_real (verifyIdeal (msg, nodeLo (v.nv topRootSite), sig)) =
      evalWithAnswerFn h_ver (verifyIdeal (msg, nodeLo (v.nv topRootSite), sig)) := by
    apply evalWithAnswerFn_congr_queriedOn
    intro q hq
    simp [h_ver, hQver q hq]
  have hver' : evalWithAnswerFn h_ver (verifyIdeal (msg, nodeLo (v.nv topRootSite), sig)) = some () :=
    hcongr.symm.trans hver
  have hrun : GoodVerificationRun h_ver v (Disclosed sd sw) sw sd := {
    circuitBind := by
      intro q s xs hfr hmatch
      by_cases hq : Q_ver q
      · simp only [h_ver, hq, ↓reduceIte] at hmatch
        exact hCirc q s xs hq hfr hmatch
      · simp only [h_ver, hq, ↓reduceIte, hfr, ansNode_combineSiteAns] at hmatch
        exfalso
        unfold matchesSite at hmatch
        split_ifs at hmatch with htop
        · subst htop; exact (xor_one_ne_self_node (v.nv topRootSite)).2 (by simpa [nodeLo_nz] using hmatch)
        · exact (xor_one_ne_self_node (v.nv s)).2 (by
            have := congrArg nodeLo hmatch; simpa [siteVal, nodeLo_nz] using this)
    wotsBind := by
      intro w ctr nd ctr0 cw0 hsw hdec
      set q := wireHWots w.l.val w.tree.val w.leaf.val ctr nd
      by_cases hq : Q_ver q
      · simp only [h_ver, hq, ↓reduceIte] at hdec
        have hRes := hWots q w (ctr % 2 ^ 24) nd ctr0 cw0 hq (wotsFrame_wireHWots w ctr nd) hsw hdec
        obtain ⟨_, hctr0Lt, _⟩ := evalWithAnswerFn_searchLoop_some h_real _ _ (htMaxCtr w.l.val) 0 ctr0 cw0 (hswReal w ctr0 cw0 hsw)
        have hc24 : ctr0 < 2 ^ 24 := by
          rw [Nat.zero_add, ← htSearchCap_M_WOTS w.l.val w.l.isLt] at hctr0Lt
          exact lt_of_lt_of_le (lt_of_lt_of_le hctr0Lt (htSearchCap_le M_WOTS w.l.val)) M_WOTS_le_pow24
        exact ⟨hRes.1.trans (Nat.mod_eq_of_lt hc24), hRes.2⟩
      · exfalso
        have hfrNone : frame q = none := by
          cases hf : frame q with
          | none => rfl
          | some res =>
            have h0 := queryTag_eq_zero_of_frame hf
            have h4 := queryTag_wireHWots w.l.val w.tree.val w.leaf.val ctr nd
            rw [h0] at h4; simp [TAG_CIRCUIT, TAG_H_WOTS] at h4
        simp only [h_ver, hq, ↓reduceIte, hfrNone, decodeWots_zero] at hdec
        cases hdec
    signedWotsValid := hcons.validWots
    htDisclosed := disclosed_htDisclosed sd sw
    bgsLeafDisclosed := disclosed_bgsLeafDisclosed sd sw
    bgsEdgeDisclosed := disclosed_bgsEdgeDisclosed sd sw
  }
  obtain ⟨p, gd, ctrs, cws, hdecSig, hdecMsg, hcov, hswAll, _, _, hsigEq⟩ :=
    localize_forgery hrun hver'
  have hqMsgMem : wireHMsg p.ctrFts.toNat p.r msg ∈
      queriedOn h_real (verifyIdeal (msg, nodeLo (v.nv topRootSite), sig)) := by
    unfold verifyIdeal
    simp only [hdecSig]
    simp [queriedOn, hQuery]
  have hqMsg : Q_ver (wireHMsg p.ctrFts.toNat p.r msg) := hQver _ hqMsgMem
  have hdecMsgReal : decodeHMsg (h_real (wireHMsg p.ctrFts.toNat p.r msg)) = some gd := by
    simpa only [h_ver, hqMsg, ↓reduceIte] using hdecMsg
  have hfrMsg : hMsgFrame (wireHMsg p.ctrFts.toNat p.r msg) = some (p.ctrFts.toNat, p.r, msg) := by
    rw [hMsgFrame_wireHMsg, Nat.mod_eq_of_lt (lt_trans p.ctrFts.isLt (by decide))]
  obtain ⟨sig', hLog', hSign', hrEq, gd'', hFts'⟩ :=
    hMsg _ p.ctrFts.toNat p.r msg gd hqMsg hfrMsg hdecMsgReal (bgsDigestCovered_occ_of_circuit hcov)
  obtain ⟨ctrFts', gd', ctrs', cws', hf', hS', hsigEq'⟩ := eval_signIdeal_honest hag hSign'
  have hftsSame : some (p.ctrFts.toNat, gd'') = some (ctrFts', gd') := by
    rw [← hrEq] at hf'; rw [← hFts', hf']
  injection hftsSame with hpFts
  rcases Prod.mk.inj hpFts with ⟨hctrEq, rfl⟩
  obtain ⟨_, hctrFtsLt, hmsg'⟩ := evalWithAnswerFn_searchLoop_some h_real _ _ M_FTS 0 ctrFts' gd'' hf'
  have hgdEq : gd = gd'' := by
    rw [hctrEq, hrEq] at hdecMsgReal
    rw [hdecMsgReal] at hmsg'; injection hmsg'
  subst hgdEq
  have hctrsEq : ctrs = ctrs' ∧ cws = cws' := by
    have hpt : ∀ l : Fin D_LAYERS, ctrs l = ctrs' l ∧ cws l = cws' l := by
      intro l
      have h1 := hswReal (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) (ctrs l) (cws l) (hswAll l)
      have h2 := hS' l
      dsimp only at h2
      have h1' : evalWithAnswerFn h_real (searchLoop (fun c =>
          wireHWots l.val (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩).tree.val
            (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf.val c
            (v.nv (honestMsgSite (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩))))
          (decodeWots l.val) (htMaxCtr l.val) 0) = some (ctrs l, cws l) := h1
      rw [h1'] at h2; injection h2 with hp; exact Prod.mk.inj hp
    exact ⟨funext fun l => (hpt l).1, funext fun l => (hpt l).2⟩
  rcases hctrsEq with ⟨rfl, rfl⟩
  have hctrBv : p.ctrFts = BitVec.ofNat 26 ctrFts' := by
    apply BitVec.eq_of_toNat_eq
    rw [hctrEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa [M_FTS, FTS_CTR_BITS] using hctrFtsLt)]
  have hsigSame : sig = sig' := by
    rw [hsigEq, hsigEq', hrEq, hctrBv]
  rwa [hsigSame]

/-! ### 3. Budget Trimming Reduction (`game idealProgram adv` → `gameTrimmed Q adv`) -/

/-- Run `adv` with explicit hash/sign budget `rem` and lifetime signing cap `srem`,
    keeping every `programs .sign` call uncut (parametrized over `programs` so Lean's
    kernel never unfolds `keygenIdeal`/`signIdeal`/`verifyIdeal`). -/
def interactTrimmed {α : Type} (programs : Programs bgs4Sizes) (sk : SecretKey) :
    OracleComp (World + SigningSpec bgs4Sizes) α → Nat → Nat → SigningLog bgs4Sizes →
    OracleComp World (Option (α × SigningLog bgs4Sizes × Nat)) :=
  OracleComp.construct
    (fun a rem _ log => pure (some (a, log, rem)))
    (fun q _ recur rem srem log =>
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            recur x rem srem log
      | .inl (.inr hq) =>
          if rem = 0 then pure none
          else (liftM (World.query (.inr hq)) : OracleComp World _) >>= fun ans =>
            recur ans (rem - 1) srem log
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure none
          else liftM (programs .sign (sk, msg)) >>= fun ans =>
            recur ans (rem - 1) (srem - 1) (log ++ [⟨msg, ans⟩]))

/-- Verification truncated to remaining budget `rem` (1 unit per hash call). -/
def verifyTrimmed (programs : Programs bgs4Sizes) (pk : PublicKey) (log : SigningLog bgs4Sizes)
    (forgery : Forgery bgs4Sizes) (rem : Nat) : OracleComp HashSpec Bool := do
  let res ← cut (fun _ => 1) (programs .verify (forgery.message, pk, forgery.signature)) rem
  match res with
  | some (some ()) => return decide (¬ log.Contains forgery.message forgery.signature)
  | _ => return false

def gameTrimmedWithSk (programs : Programs bgs4Sizes) (Q : Nat) (adv : Adversary bgs4Sizes)
    (sk : SecretKey) : OracleComp World Bool := do
  let some pk ← liftM (programs .keygen sk) | return false
  let res ← interactTrimmed programs sk (adv pk) Q (min Q LIFETIME) []
  match res with
  | none => return false
  | some (none, _, _) => return false
  | some (some forgery, log, remAfter) =>
      liftM (verifyTrimmed programs pk log forgery remAfter)

def gameTrimmed (programs : Programs bgs4Sizes) (Q : Nat) (adv : Adversary bgs4Sizes) :
    OracleComp World Bool := do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  gameTrimmedWithSk programs Q adv sk

theorem eval_cut_hash_of_le {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    ∀ rem, calls h p ≤ rem →
      evalWithAnswerFn h (cut (fun _ => 1) p rem) = some (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem _; rfl
  | query_bind q k ih =>
    intro rem hle
    rw [cut_query]
    have hcalls : calls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        1 + calls h (k (h q)) := rfl
    rw [hcalls] at hle
    rw [if_pos (by omega : 1 ≤ rem)]
    change evalWithAnswerFn h (cut (fun _ => 1) (k (h q)) (rem - 1)) =
      some (evalWithAnswerFn h (k (h q)))
    exact ih (h q) (rem - 1) (by omega)

theorem eval_cut_hash_of_gt {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    ∀ rem, rem < calls h p →
      evalWithAnswerFn h (cut (fun _ => 1) p rem) = none := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem hlt; simp [calls] at hlt
  | query_bind q k ih =>
    intro rem hlt
    rw [cut_query]
    have hcalls : calls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        1 + calls h (k (h q)) := rfl
    rw [hcalls] at hlt
    by_cases h1 : 1 ≤ rem
    · rw [if_pos h1]
      change evalWithAnswerFn h (cut (fun _ => 1) (k (h q)) (rem - 1)) = none
      exact ih (h q) (rem - 1) (by omega)
    · rw [if_neg h1]; rfl

private theorem signIdeal_eq_bind (sk : SecretKey) (msg : Message) :
    ∃ k, idealProgram .sign (sk, msg) = hQuery (wirePrfMsg (skPrfOf sk) msg) >>= k :=
  ⟨_, rfl⟩

theorem calls_signIdeal_pos (h : Hash) (sk : SecretKey) (msg : Message) :
    1 ≤ calls h (idealProgram .sign (sk, msg)) := by
  obtain ⟨k, hk⟩ := signIdeal_eq_bind sk msg
  rw [hk, calls_bind, calls_hQuery]
  exact Nat.le_add_right 1 _

private theorem runFixed_mono_cost {α : Type} (h : Hash) (p : OracleComp World α)
    (u : Nat) {r : α × Nat} (hr : r ∈ support (runFixed h p u)) : u ≤ r.2 := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a =>
    simp only [runFixed_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact le_rfl
  | query_bind q k ih =>
    rw [runFixed_query, mem_support_bind_iff] at hr
    rcases hr with ⟨v, _, hv⟩
    exact le_trans (Nat.le_add_right u (hashCost q)) (ih v (u + hashCost q) hv)

private theorem simulateQ_fixed_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftM_bind]
    change simulateQ (fixed h) ((liftM (World.query (.inr q)) : OracleComp World _) >>= _) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change pure (h q) >>= (fun v => simulateQ (fixed h) (liftM (k v))) = _
    rw [pure_bind, ih]
    rfl

private theorem interactTrimmed_pure {α : Type} (programs : Programs bgs4Sizes) (sk : SecretKey)
    (a : α) (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk (pure a) rem srem log = pure (some (a, log, rem)) := rfl

private theorem interactTrimmed_query {α : Type} (programs : Programs bgs4Sizes) (sk : SecretKey)
    (q : (World + SigningSpec bgs4Sizes).Domain)
    (k : (World + SigningSpec bgs4Sizes).Range q → OracleComp (World + SigningSpec bgs4Sizes) α)
    (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk
        ((liftM ((World + SigningSpec bgs4Sizes).query q) :
            OracleComp (World + SigningSpec bgs4Sizes) ((World + SigningSpec bgs4Sizes).Range q)) >>= k)
        rem srem log =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            interactTrimmed programs sk (k x) rem srem log
      | .inl (.inr hq) =>
          if rem = 0 then pure none
          else (liftM (World.query (.inr hq)) : OracleComp World _) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) srem log
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure none
          else liftM (programs .sign (sk, msg)) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) (srem - 1) (log ++ [⟨msg, ans⟩]) := by
  cases q with
  | inl wq => cases wq <;> rfl
  | inr msg => rfl

private theorem runFixed_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp World α) (u : Nat) :
    runFixed h (f <$> p) u = (fun r => (f r.1, r.2)) <$> runFixed h p u := by
  rw [map_eq_pure_bind, runFixed_bind, map_eq_pure_bind]
  exact bind_congr fun r => by simp only [runFixed_pure]

private theorem fixed_interact_le_trimmed {α : Type} (programs : Programs bgs4Sizes)
    (hsignPos : ∀ h sk msg, 1 ≤ calls h (programs .sign (sk, msg)))
    (h : Hash) (sk : SecretKey) (Q : Nat)
    (a : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ (u rem srem : Nat) (log0 : SigningLog bgs4Sizes)
      (km : (α × SigningLog bgs4Sizes) × Nat → ProbComp Bool)
      (kt : Option (α × SigningLog bgs4Sizes × Nat) → ProbComp Bool),
      Q ≤ u + rem →
      log0.length ≤ u →
      min Q LIFETIME ≤ log0.length + srem →
      (∀ (x : α) (logSuf : SigningLog bgs4Sizes) (uf : Nat),
        uf ≤ Q → (log0 ++ logSuf).length ≤ LIFETIME →
        Pr[= true | km ((x, log0 ++ logSuf), uf)] = 0 ∨
        (∀ remf, Q ≤ uf + remf →
          Pr[= true | km ((x, log0 ++ logSuf), uf)] ≤ Pr[= true | kt (some (x, log0 ++ logSuf, remf))])) →
      (∀ (x : α) (logSuf : SigningLog bgs4Sizes) (uf : Nat),
        (Q < uf ∨ LIFETIME < (log0 ++ logSuf).length) →
        Pr[= true | km ((x, log0 ++ logSuf), uf)] = 0) →
      Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
          (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
          signingOracle programs sk) a).run) u >>= fun r =>
          km ((r.1.1, log0 ++ r.1.2), r.2)] ≤
      Pr[= true | simulateQ (fixed h) (interactTrimmed programs sk a rem srem log0) >>= kt] := by
  induction a using OracleComp.inductionOn with
  | pure x =>
    intro u rem srem log0 km kt hQ _ _ hcont hzero
    rw [interactTrimmed_pure]
    simp only [simulateQ_pure, WriterT.run_pure, runFixed_pure, pure_bind]
    have hempty : (∅ : SigningLog bgs4Sizes) = [] := rfl
    rw [hempty, List.append_nil]
    by_cases hcond : u ≤ Q ∧ log0.length ≤ LIFETIME
    · rcases hcont x [] u hcond.1 (by simpa using hcond.2) with h0 | hle
      · rw [List.append_nil] at h0; rw [h0]; exact zero_le
      · simpa only [List.append_nil] using hle rem hQ
    · have hbad : Q < u ∨ LIFETIME < (log0 ++ []).length := by simp; omega
      have h0 := hzero x [] u hbad
      rw [List.append_nil] at h0
      rw [h0]; exact zero_le
  | query_bind q k ih =>
    intro u rem srem log0 km kt hQ hlogU hsrem hcont hzero
    rw [interactTrimmed_query]
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
    cases q with
    | inl wq =>
      have hof : ((QueryImpl.ofLift World (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
          signingOracle programs sk) (.inl wq)).run =
          ((liftM (World.query wq) : OracleComp World _) >>= fun x => pure (x, ([] : SigningLog bgs4Sizes))) := by
        change (liftM (liftM (World.query wq) : OracleComp World _) :
            WriterT (SigningLog bgs4Sizes) (OracleComp World) _).run = _
        rw [WriterT.run_liftM, map_eq_pure_bind]
        rfl
      rw [hof, bind_assoc]
      simp only [pure_bind]
      have hnil : ∀ (s : α × SigningLog bgs4Sizes),
          (([] : SigningLog bgs4Sizes) ++ s.2) = s.2 := fun _ => List.nil_append _
      simp only [hnil]
      cases wq with
      | inl coin =>
        dsimp only
        rw [runFixed_query, simulateQ_bind, simulateQ_spec_query, bind_assoc, bind_assoc]
        simp only [fixed, hashCost, Nat.add_zero]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum; intro x
        apply mul_le_mul' le_rfl
        have hmap : (fun p : α × SigningLog bgs4Sizes => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        exact ih x u rem srem log0 km kt hQ hlogU hsrem hcont hzero
      | inr hq =>
        dsimp only
        rw [runFixed_query, bind_assoc]
        simp only [fixed, hashCost, pure_bind]
        have hmap : (fun p : α × SigningLog bgs4Sizes => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        by_cases hrem0 : rem = 0
        · rw [if_pos hrem0]
          have hlhs : Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
              (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
              signingOracle programs sk) (k (h hq))).run) (u + 1) >>= fun r =>
              km ((r.1.1, log0 ++ r.1.2), r.2)] = 0 := by
            rw [probOutput_bind_eq_tsum]
            refine ENNReal.tsum_eq_zero.mpr fun r => ?_
            by_cases hr : r ∈ support (runFixed h ((simulateQ (QueryImpl.ofLift World
                (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
                signingOracle programs sk) (k (h hq))).run) (u + 1))
            · have hge := runFixed_mono_cost h _ (u + 1) hr
              rw [hzero r.1.1 r.1.2 r.2 (Or.inl (by omega)), mul_zero]
            · rw [(probOutput_eq_zero_iff _ _).mpr hr, zero_mul]
          rw [hlhs]; exact zero_le
        · rw [if_neg hrem0, simulateQ_bind, simulateQ_spec_query]
          change _ ≤ Pr[= true | (pure (h hq) >>= fun ans =>
            simulateQ (fixed h) (interactTrimmed programs sk (k ans) (rem - 1) srem log0)) >>= kt]
          rw [pure_bind]
          exact ih (h hq) (u + 1) (rem - 1) srem log0 km kt (by omega) (by omega) hsrem hcont hzero
    | inr msg =>
      dsimp only
      have hsg : ((QueryImpl.ofLift World (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
          signingOracle programs sk) (.inr msg)).run =
          (liftM (programs .sign (sk, msg)) >>= fun ans => pure (ans, [⟨msg, ans⟩])) :=
        signingOracle_run programs sk msg
      rw [hsg, bind_assoc]
      simp only [pure_bind]
      rw [runFixed_bind, runFixed_liftM, bind_assoc, pure_bind, runFixed_map, bind_map_left]
      set ans := evalWithAnswerFn h (programs .sign (sk, msg))
      set cs := calls h (programs .sign (sk, msg))
      have hcs : 1 ≤ cs := hsignPos h sk msg
      by_cases hstop : rem = 0 ∨ srem = 0
      · rw [if_pos hstop]
        have hlhs : Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
            (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
            signingOracle programs sk) (k ans)).run) (u + cs) >>= fun r =>
            km ((r.1.1, log0 ++ ([⟨msg, ans⟩] ++ r.1.2)), r.2)] = 0 := by
          rw [probOutput_bind_eq_tsum]
          refine ENNReal.tsum_eq_zero.mpr fun r => ?_
          by_cases hr : r ∈ support (runFixed h ((simulateQ (QueryImpl.ofLift World
              (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
              signingOracle programs sk) (k ans)).run) (u + cs))
          · have hge := runFixed_mono_cost h _ (u + cs) hr
            have hbad : Q < r.2 ∨ LIFETIME < (log0 ++ (([⟨msg, ans⟩] : SigningLog bgs4Sizes) ++ r.1.2)).length := by
              rcases hstop with rfl | rfl
              · left; omega
              · simp only [List.length_append, List.length_cons, List.length_nil]
                by_cases hQL : Q ≤ LIFETIME
                · left; have : Q ≤ log0.length := by omega
                  omega
                · right; have : LIFETIME ≤ log0.length := by omega
                  omega
            rw [hzero r.1.1 (([⟨msg, ans⟩] : SigningLog bgs4Sizes) ++ r.1.2) r.2 hbad, mul_zero]
          · rw [(probOutput_eq_zero_iff _ _).mpr hr, zero_mul]
        simpa only [Function.comp_apply] using hlhs.trans_le zero_le
      · rw [if_neg hstop, simulateQ_bind, simulateQ_fixed_liftM, bind_assoc, pure_bind]
        have hremPos : 1 ≤ rem := by omega
        have hsremPos : 1 ≤ srem := by omega
        have hih := ih ans (u + cs) (rem - 1) (srem - 1) (log0 ++ [⟨msg, ans⟩]) km kt
          (by omega) (by simp; omega) (by simp; omega)
          (fun x logSuf uf huf hlen => by
            simpa only [List.append_assoc] using hcont x ([⟨msg, ans⟩] ++ logSuf) uf huf (by simpa only [List.append_assoc] using hlen))
          (fun x logSuf uf hbad => by
            simpa only [List.append_assoc] using hzero x ([⟨msg, ans⟩] ++ logSuf) uf (by simpa only [List.append_assoc] using hbad))
        simpa only [Function.comp_apply, List.append_assoc] using hih

private theorem fixed_real_le_trimmed (programs : Programs bgs4Sizes)
    (hsignPos : ∀ h sk msg, 1 ≤ calls h (programs .sign (sk, msg)))
    (h : Hash) (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | runFixed h (game programs adv) 0] ≤
      Pr[= true | simulateQ (fixed h) (gameTrimmed programs Q adv)] := by
  have hproj (m : ProbComp (Bool × Nat)) :
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | m] =
        Pr[= true | m >>= fun r => pure (r.1 && decide (r.2 ≤ Q))] := by
    rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
    apply tsum_congr; intro ⟨b, u⟩
    by_cases hb : b = true ∧ u ≤ Q <;> simp [hb]
  rw [hproj]
  unfold game gameTrimmed gameTrimmedWithSk
  simp only [runFixed_bind, simulateQ_bind, bind_assoc]
  have hsk1 : runFixed h (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) 0 =
      ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => pure (sk, 0) := by
    have hcomp : ∀ (p : ProbComp SecretKey),
        runFixed h (liftM p : OracleComp World SecretKey) 0 = p >>= fun sk => pure (sk, 0) := by
      intro p
      induction p using OracleComp.inductionOn with
      | pure a => simp [runFixed_pure]
      | query_bind q k ih =>
        rw [liftM_bind]
        change runFixed h ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) 0 = _
        rw [runFixed_query, bind_assoc]
        change (query (spec := unifSpec) q >>= fun v => runFixed h (liftM (k v)) 0) = _
        exact bind_congr fun v => ih v
    exact hcomp _
  have hsk2 : simulateQ (fixed h) (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) =
      ($ᵗ SecretKey : ProbComp SecretKey) := by
    have hcomp : ∀ (p : ProbComp SecretKey),
        simulateQ (fixed h) (liftM p : OracleComp World SecretKey) = p := by
      intro p
      induction p using OracleComp.inductionOn with
      | pure a => simp
      | query_bind q k ih =>
        rw [liftM_bind]
        change simulateQ (fixed h) ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) = _
        rw [simulateQ_bind, simulateQ_spec_query]
        change query (spec := unifSpec) q >>= (fun v => simulateQ (fixed h) (liftM (k v))) = _
        exact bind_congr fun v => ih v
    exact hcomp _
  rw [hsk1, hsk2, bind_assoc]
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro sk
  apply mul_le_mul' le_rfl
  simp only [pure_bind, runFixed_liftM, simulateQ_fixed_liftM, Nat.zero_add]
  generalize hkgVal : (evalWithAnswerFn h (programs .keygen sk) : Option PublicKey) = kgOpt
  cases kgOpt with
  | none => simp [runFixed_pure]
  | some pk =>
    dsimp only
    rw [runFixed_bind, simulateQ_bind, bind_assoc]
    set u0 := calls h (programs .keygen sk)
    let km : (Option (Forgery bgs4Sizes) × SigningLog bgs4Sizes) × Nat → ProbComp Bool :=
      fun r =>
        match r.1.1 with
        | none => pure false
        | some forgery =>
            let chk := evalWithAnswerFn h (checkForgery programs pk r.1.2 forgery)
            let cv := calls h (checkForgery programs pk r.1.2 forgery)
            pure ((decide r.1.2.WithinLifetime && chk) && decide (r.2 + cv ≤ Q))
    let kt : Option (Option (Forgery bgs4Sizes) × SigningLog bgs4Sizes × Nat) → ProbComp Bool :=
      fun res =>
        match res with
        | none => pure false
        | some (none, _, _) => pure false
        | some (some forgery, log, remAfter) =>
            pure (evalWithAnswerFn h (verifyTrimmed programs pk log forgery remAfter))
    have hmid :
        Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
            (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
            signingOracle programs sk) (adv pk)).run) u0 >>= fun r =>
            km ((r.1.1, [] ++ r.1.2), r.2)] ≤
        Pr[= true | simulateQ (fixed h) (interactTrimmed programs sk (adv pk) Q (min Q LIFETIME) []) >>= kt] := by
      apply fixed_interact_le_trimmed programs hsignPos h sk Q (adv pk) u0 Q (min Q LIFETIME) [] km kt
        (by omega) (by simp) (by simp)
      · intro fin logSuf uf huf hlen
        cases fin with
        | none => left; simp [km]
        | some forgery =>
          right; intro remf hQrem
          simp only [km, kt, List.nil_append, probOutput_pure]
          have hcv : calls h (checkForgery programs pk logSuf forgery) =
              calls h (programs .verify (forgery.message, pk, forgery.signature)) := by
            simp [checkForgery]
          have hchk : evalWithAnswerFn h (checkForgery programs pk logSuf forgery) =
              ((evalWithAnswerFn h (programs .verify (forgery.message, pk, forgery.signature))).isSome &&
                decide (¬ logSuf.Contains forgery.message forgery.signature)) := by
            simp [checkForgery]
          rw [hcv, hchk]
          by_cases hbud : uf + calls h (programs .verify (forgery.message, pk, forgery.signature)) ≤ Q
          · have hleRem : calls h (programs .verify (forgery.message, pk, forgery.signature)) ≤ remf := by omega
            have hcut := eval_cut_hash_of_le h (programs .verify (forgery.message, pk, forgery.signature)) remf hleRem
            unfold verifyTrimmed
            rw [evalWithAnswerFn_bind, hcut]
            cases evalWithAnswerFn h (programs .verify (forgery.message, pk, forgery.signature)) with
            | none => simp
            | some u =>
              cases u
              by_cases hmem : logSuf.Contains forgery.message forgery.signature
              · simp [hbud, hmem]
              · simp [hbud, hmem]; split_ifs <;> simp
          · simp [hbud]
      · intro fin logSuf uf hbad
        cases fin with
        | none => simp [km]
        | some forgery =>
          simp only [km, List.nil_append]
          rcases hbad with hQlt | hLlt
          · have : ¬ (uf + calls h (checkForgery programs pk logSuf forgery) ≤ Q) := by omega
            simp [this]
          · have : ¬ logSuf.WithinLifetime := by unfold SigningLog.WithinLifetime; simp at hLlt; omega
            simp [this]
    refine le_trans (le_of_eq (congrArg (fun m => Pr[= true | m]) ?_))
      (le_trans hmid (le_of_eq (congrArg (fun m => Pr[= true | m]) ?_)))
    · unfold interact
      apply bind_congr; intro ⟨⟨fin, log⟩, uf⟩
      cases fin with
      | none => simp [km, runFixed_pure]
      | some forgery =>
        simp only [km, List.nil_append, runFixed_bind, runFixed_liftM, runFixed_pure, pure_bind]
    · apply bind_congr; intro res
      cases res with
      | none => simp [kt]
      | some p =>
        rcases p with ⟨fin, log, remAfter⟩
        cases fin with
        | none => simp [kt]
        | some forgery => simp [kt, simulateQ_fixed_liftM]

/-- Budget trimming theorem: the counted real experiment winning within `Q` queries is bounded
    by the trimmed world game `gameTrimmed idealProgram Q adv`. -/
theorem real_le_trimmed (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] := by
  unfold experiment
  rw [← shared_count_eq_counted (game idealProgram adv) ∅]
  have hEv : Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] =
      Pr[fun b => b = true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] :=
    (probEvent_eq_eq_probOutput _ true).symm
  rw [hEv]
  exact shared_event_le (count (game idealProgram adv) 0) (gameTrimmed idealProgram Q adv)
    (fun r => r.1 = true ∧ r.2 ≤ Q) (fun b => b = true)
    (fun h => by
      rw [probEvent_eq_eq_probOutput]
      exact fixed_real_le_trimmed idealProgram calls_signIdeal_pos h adv Q)

/-! ### 4. Eager Full-Overlay, Search Absorption, and Patching Laws -/

/-! #### 4a. Generic Sampling Primitives (`sampleVec`, `sampleFn`, Bijection Absorption) -/

/-- Sample `M` independent uniform 256-bit answers recursively (symbolic in `M`, never instantiates
    `Fintype` on `Fin M → BitVec 256`). -/
def sampleVec : (M : Nat) → ProbComp (Fin M → BitVec 256)
  | 0 => pure Fin.elim0
  | M + 1 => do
      let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      let tail ← sampleVec M
      return Fin.cons y tail

@[simp] theorem probFailure_sampleVec : ∀ M, Pr[⊥ | sampleVec M] = 0
  | 0 => by simp [sampleVec]
  | M + 1 => by simp [sampleVec]

/-- Sample a total function `α → β` independently from `m` on keys in `L`, returning `dflt`
    outside `L`. Works for any `m : ProbComp β` without `Fintype` or `SampleableType`. -/
def sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : ProbComp β) :
    ProbComp (α → β) :=
  match L with
  | [] => pure (fun _ => dflt)
  | a :: rest => do
      let v ← m
      let f ← sampleFn rest dflt m
      return Function.update f a v

theorem probFailure_sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β)
    (m : ProbComp β) :
    Pr[⊥ | sampleFn L dflt m] = 0 := by
  induction L with
  | nil => simp [sampleFn]
  | cons a rest ih => simp [sampleFn]

theorem evalSPMF_bind_left {α β : Type} {m1 m2 : ProbComp α}
    (h : 𝒮[m1] = 𝒮[m2]) (k : α → ProbComp β) :
    𝒮[m1 >>= k] = 𝒮[m2 >>= k] := by
  simp only [evalSPMF_bind, h]

theorem evalSPMF_bind_const_of_probFailure_zero {α β : Type}
    (m : ProbComp α) (hm : Pr[⊥ | m] = 0) (k : ProbComp β) :
    𝒮[m >>= fun _ => k] = 𝒮[k] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, hm, tsub_zero, one_mul]

theorem tsum_probOutput_of_probFailure_zero {α : Type}
    (m : ProbComp α) (hm : Pr[⊥ | m] = 0) :
    ∑' a : α, Pr[= a | m] = 1 := by
  rw [tsum_probOutput_eq_sub, hm, tsub_zero]

theorem sampleFn_erase {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (dflt : β)
    (m : ProbComp β) (a : α) (ha : a ∈ L) :
    𝒮[sampleFn L dflt m] =
      𝒮[m >>= fun v => sampleFn (L.erase a) dflt m >>= fun f => pure (Function.update f a v)] := by
  induction L with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxNot, hndRest⟩
    by_cases hax : a = x
    · subst hax
      simp [sampleFn, List.erase_cons_head]
    · have haRest : a ∈ rest := by
        rcases List.mem_cons.mp ha with rfl | hr
        · exact absurd rfl hax
        · exact hr
      have herase : (x :: rest).erase a = x :: rest.erase a := List.erase_cons_tail (by simp [Ne.symm hax])
      rw [herase]
      simp only [sampleFn, bind_assoc, pure_bind]
      trans 𝒮[m >>= fun vx => m >>= fun va => sampleFn (rest.erase a) dflt m >>= fun f =>
          pure (Function.update (Function.update f a va) x vx)]
      · apply evalSPMF_bind_congr' _; intro vx
        simpa only [bind_assoc, pure_bind] using
          evalSPMF_bind_left (ih hndRest haRest) (fun f => pure (Function.update f x vx))
      · rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _; intro va
        apply evalSPMF_bind_congr' _; intro vx
        apply evalSPMF_bind_congr' _; intro f
        rw [Function.update_comm hax]

theorem sampleFn_update_absorb {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (dflt : β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) (a : α) (ha : a ∈ L)
    (k : (α → β) → ProbComp γ) :
    𝒮[m >>= fun v => sampleFn L dflt m >>= fun f => k (Function.update f a v)] =
      𝒮[sampleFn L dflt m >>= k] := by
  rw [evalSPMF_bind_left (sampleFn_erase L hnd dflt m a ha) k]
  simp only [bind_assoc, pure_bind]
  trans 𝒮[m >>= fun v => m >>= fun v0 => sampleFn (L.erase a) dflt m >>= fun f =>
      k (Function.update (Function.update f a v0) a v)]
  · apply evalSPMF_bind_congr' _; intro v
    simpa only [bind_assoc, pure_bind] using
      evalSPMF_bind_left (sampleFn_erase L hnd dflt m a ha) (fun f => k (Function.update f a v))
  · apply evalSPMF_bind_congr' _; intro v
    have hupd : ∀ (v0 : β) (f : α → β), Function.update (Function.update f a v0) a v = Function.update f a v :=
      fun v0 f => Function.update_idem (f := f) (a := a) v0 v
    simp_rw [hupd]
    exact evalSPMF_bind_const_of_probFailure_zero m hm _

/-- Uniformity of `combineSiteAns` on `Node × BitVec 127`. -/
private theorem uniform_combineSiteAns :
    𝒮[($ᵗ Node : ProbComp Node) >>= fun nd =>
        ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun hi => pure (combineSiteAns nd hi)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 256]
  have hnd : ∀ nd : Node,
      Pr[= y | ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun hi => pure (combineSiteAns nd hi)] =
      if nd = ansNode y then ((2 ^ 127 : Nat) : ENNReal)⁻¹ else 0 := by
    intro nd
    rw [probOutput_bind_eq_tsum]
    by_cases h : nd = ansNode y
    · subst h
      rw [if_pos rfl, tsum_eq_single (y.extractLsb' 129 127)]
      · have hre : combineSiteAns (ansNode y) (y.extractLsb' 129 127) = y := splitSiteAns.left_inv y
        simp [hre, probOutput_uniformSample, card_bitVec_any 127]
      · intro hi hne
        have hne' : y ≠ combineSiteAns (ansNode y) hi := fun heq => by
          have := congrArg (fun a => a.extractLsb' 129 127) heq
          simp at this
          exact hne this.symm
        simp [hne']
    · rw [if_neg h]
      refine ENNReal.tsum_eq_zero.mpr fun hi => ?_
      have hne' : y ≠ combineSiteAns nd hi := fun heq => by
        have := congrArg ansNode heq
        simp at this
        exact h this.symm
      simp [hne']
  simp_rw [hnd]
  rw [tsum_eq_single (ansNode y) (fun nd hne => by simp [hne])]
  simp only [↓reduceIte, probOutput_uniformSample, card_bitVec_any 129]
  rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
  congr 1; norm_cast

/-- Uniformity of `combinePrfAns` on `BitVec 128 × BitVec 128`. -/
private theorem uniform_combinePrfAns :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi => pure (combinePrfAns lo hi)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 256]
  have hlo : ∀ lo : BitVec 128,
      Pr[= y | ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi => pure (combinePrfAns lo hi)] =
      if lo = y.extractLsb' 0 128 then ((2 ^ 128 : Nat) : ENNReal)⁻¹ else 0 := by
    intro lo
    rw [probOutput_bind_eq_tsum]
    by_cases h : lo = y.extractLsb' 0 128
    · subst h
      rw [if_pos rfl, tsum_eq_single (y.extractLsb' 128 128)]
      · have hre : combinePrfAns (y.extractLsb' 0 128) (y.extractLsb' 128 128) = y := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi'
          simp only [combinePrfAns, BitVec.getLsbD_append]
          by_cases h128 : i < 128
          · simp [h128]
          · simp [h128, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
        simp [hre, probOutput_uniformSample, card_bitVec_any 128]
      · intro hi hne
        have hne' : y ≠ combinePrfAns (y.extractLsb' 0 128) hi := fun heq => by
          have := congrArg (fun a => a.extractLsb' 128 128) heq
          simp at this
          exact hne this.symm
        simp [hne']
    · rw [if_neg h]
      refine ENNReal.tsum_eq_zero.mpr fun hi => ?_
      have hne' : y ≠ combinePrfAns lo hi := fun heq => by
        have := congrArg (fun a => a.extractLsb' 0 128) heq
        simp at this
        exact h this.symm
      simp [hne']
  simp_rw [hlo]
  rw [tsum_eq_single (y.extractLsb' 0 128) (fun lo hne => by simp [hne])]
  simp only [↓reduceIte, probOutput_uniformSample, card_bitVec_any 128]
  rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
  congr 1; norm_cast

/-- Replacing the low 128 bits of a uniform 256-bit word with an independent uniform 128-bit word
    keeps the 256-bit word uniform. -/
private theorem uniform_combinePrfAns_lo :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        pure (combinePrfAns lo (y.extractLsb' 128 128))] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  have h1 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      pure (combinePrfAns lo (y.extractLsb' 128 128))] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _lo0 =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
        pure (combinePrfAns lo hi)] := by
    apply evalSPMF_bind_congr' _; intro lo
    simpa only [bind_assoc, pure_bind, extractHi_combinePrfAns] using
      evalSPMF_bind_left uniform_combinePrfAns.symm (fun y => pure (combinePrfAns lo (y.extractLsb' 128 128)))
  rw [h1]
  have h2 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _lo0 =>
      ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
      pure (combinePrfAns lo hi)] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
        pure (combinePrfAns lo hi)] := by
    apply evalSPMF_bind_congr' _; intro lo
    exact evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 128) (by simp) _
  rw [h2]
  exact uniform_combinePrfAns

/-- Single-coordinate absorption into `tableDraw D`. -/
private theorem tableDraw_update_absorb {α : Type} (D : Finset Query) (q : Query) (hq : q ∈ D)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ v)] =
      𝒮[tableDraw D >>= k] := by
  classical
  unfold tableDraw
  let _ : SampleableType (D → BitVec 256) := FiniteTable.tableSampler D
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) (⟨q, hq⟩ : D)
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

/-- Low-128-bit single-coordinate absorption into `tableDraw D`. -/
private theorem tableDraw_update_lo_absorb {α : Type} (D : Finset Query) (q : Query) (hq : q ∈ D)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128)))] =
      𝒮[tableDraw D >>= k] := by
  have h1 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128)))] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        tableDraw D >>= fun g =>
        k (Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)))] := by
    apply evalSPMF_bind_congr' _; intro lo
    symm
    have hab := tableDraw_update_absorb D q hq (fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128))))
    have heq : ∀ (y : BitVec 256) (g : D → BitVec 256),
        Function.update (Function.update g ⟨q, hq⟩ y) ⟨q, hq⟩
          (combinePrfAns lo (((Function.update g ⟨q, hq⟩ y) ⟨q, hq⟩).extractLsb' 128 128)) =
        Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)) := by
      intro y g
      simp only [Function.update_self, Function.update_idem]
    simpa only [heq] using hab
  rw [h1]
  have h2 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)))] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
        tableDraw D >>= fun g => k (Function.update g ⟨q, hq⟩ v)] := by
    simpa only [bind_assoc, pure_bind] using
      evalSPMF_bind_left uniform_combinePrfAns_lo (fun v => tableDraw D >>= fun g => k (Function.update g ⟨q, hq⟩ v))
  rw [h2]
  exact tableDraw_update_absorb D q hq k

/-! #### 4b. Search-Prefix Overlay and Target Patching (Symbolic in `M`) -/

/-- Pure functional version of `searchLoop` over a vector `raw : Fin M → BitVec 256`. -/
def firstSome {β : Type} (dec : BitVec 256 → Option β) :
    (M : Nat) → (Fin M → BitVec 256) → Option (Nat × β)
  | 0, _ => none
  | M + 1, raw =>
      match dec (raw 0) with
      | some b => some (0, b)
      | none => (fun p => (p.1 + 1, p.2)) <$> firstSome dec M (fun i => raw i.succ)

/-- Whether counter `c` lies in the prefix visited by `firstSome dec M raw`
    (i.e. `c < M` and all indices `< c` decoded to `none`). -/
def inSearchPrefix {β : Type} (dec : BitVec 256 → Option β) (M : Nat)
    (raw : Fin M → BitVec 256) (c : Nat) : Prop :=
  ∃ hc : c < M, ∀ c' (hc' : c' < c), dec (raw ⟨c', lt_trans hc' hc⟩) = none

theorem firstSome_some_spec {β : Type} (dec : BitVec 256 → Option β) :
    ∀ (M : Nat) (raw : Fin M → BitVec 256) (c0 : Nat) (b : β),
      firstSome dec M raw = some (c0, b) →
      ∃ hc0 : c0 < M,
        dec (raw ⟨c0, hc0⟩) = some b ∧
        (∀ c' (hc' : c' < c0), dec (raw ⟨c', lt_trans hc' hc0⟩) = none) ∧
        (∀ c, inSearchPrefix dec M raw c ↔ c ≤ c0) := by
  intro M
  induction M with
  | zero => intro raw c0 b h; simp [firstSome] at h
  | succ M ih =>
    intro raw c0 b h
    unfold firstSome at h
    cases h0 : dec (raw 0) with
    | some b0 =>
      rw [h0] at h
      injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      refine ⟨Nat.zero_lt_succ M, h0, fun c' hc' => absurd hc' (Nat.not_lt_zero _), fun c => ?_⟩
      constructor
      · rintro ⟨hc, hprev⟩
        by_contra hpos
        have hlt : 0 < c := by omega
        have := hprev 0 hlt
        rw [show (⟨0, lt_trans hlt hc⟩ : Fin (M + 1)) = 0 from rfl, h0] at this
        cases this
      · intro hle
        have hc0 : c = 0 := by omega
        subst hc0
        exact ⟨Nat.zero_lt_succ M, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
    | none =>
      rw [h0] at h
      cases ht : firstSome dec M (fun i => raw i.succ) with
      | none => rw [ht] at h; simp at h
      | some p =>
        rw [ht] at h; rcases p with ⟨c1, b1⟩
        change some (c1 + 1, b1) = some (c0, b) at h
        injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        obtain ⟨hc1, hdec1, hprev1, hpref1⟩ := ih (fun i => raw i.succ) c1 b1 ht
        refine ⟨Nat.succ_lt_succ hc1, hdec1, ?_, fun c => ?_⟩
        · intro c' hc'
          cases c' with
          | zero => exact h0
          | succ k => exact hprev1 k (Nat.lt_of_succ_lt_succ hc')
        · constructor
          · rintro ⟨hc, hprev⟩
            cases c with
            | zero => exact Nat.zero_le _
            | succ k =>
              have hk : inSearchPrefix dec M (fun i => raw i.succ) k :=
                ⟨Nat.lt_of_succ_lt_succ hc, fun c' hc' => hprev (c' + 1) (Nat.succ_lt_succ hc')⟩
              exact Nat.succ_le_succ ((hpref1 k).mp hk)
          · intro hle
            cases c with
            | zero => exact ⟨Nat.zero_lt_succ M, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
            | succ k =>
              obtain ⟨hk, hprevk⟩ := (hpref1 k).mpr (Nat.le_of_succ_le_succ hle)
              refine ⟨Nat.succ_lt_succ hk, fun c' hc' => ?_⟩
              cases c' with
              | zero => exact h0
              | succ j => exact hprevk j (Nat.lt_of_succ_lt_succ hc')

theorem firstSome_none_spec {β : Type} (dec : BitVec 256 → Option β) :
    ∀ (M : Nat) (raw : Fin M → BitVec 256),
      firstSome dec M raw = none →
      (∀ c (hc : c < M), dec (raw ⟨c, hc⟩) = none) ∧
      (∀ c, inSearchPrefix dec M raw c ↔ c < M) := by
  intro M
  induction M with
  | zero =>
    intro raw _
    exact ⟨fun c hc => absurd hc (Nat.not_lt_zero _),
      fun c => ⟨fun ⟨hc, _⟩ => hc, fun hc => absurd hc (Nat.not_lt_zero _)⟩⟩
  | succ M ih =>
    intro raw h
    unfold firstSome at h
    cases h0 : dec (raw 0) with
    | some b => rw [h0] at h; cases h
    | none =>
      rw [h0] at h
      cases ht : firstSome dec M (fun i => raw i.succ) with
      | some p => rw [ht] at h; simp at h
      | none =>
        obtain ⟨hdec, hpref⟩ := ih (fun i => raw i.succ) ht
        refine ⟨fun c hc => ?_, fun c => ?_⟩
        · cases c with
          | zero => exact h0
          | succ k => exact hdec k (Nat.lt_of_succ_lt_succ hc)
        · constructor
          · rintro ⟨hc, _⟩; exact hc
          · intro hc
            refine ⟨hc, fun c' hc' => ?_⟩
            cases c' with
            | zero => exact h0
            | succ j => exact hdec j (by omega)

/-- Evaluating `searchLoop` when `h` matches `raw` on `inSearchPrefix` yields `firstSome`. -/
theorem eval_searchLoop_eq_firstSome {β : Type} (h : Hash) (qAt : Nat → Query)
    (dec : BitVec 256 → Option β) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256),
      (∀ (c : Fin M), inSearchPrefix dec M raw c.val → h (qAt (start + c.val)) = raw c) →
      evalWithAnswerFn h (searchLoop qAt dec M start) =
        (fun p => (start + p.1, p.2)) <$> firstSome dec M raw := by
  intro M
  induction M with
  | zero =>
    intro start raw _
    simp [searchLoop, firstSome]
  | succ M ih =>
    intro start raw hag
    unfold searchLoop firstSome
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have h0in : inSearchPrefix dec (M + 1) raw 0 :=
      ⟨Nat.zero_lt_succ M, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
    have hq0 : h (qAt start) = raw 0 := by
      have := hag 0 h0in
      simpa using this
    rw [hq0]
    cases hd0 : dec (raw 0) with
    | some b =>
      simp [evalWithAnswerFn_pure]
    | none =>
      have hagTail : ∀ (c : Fin M), inSearchPrefix dec M (fun i => raw i.succ) c.val →
          h (qAt ((start + 1) + c.val)) = raw c.succ := by
        intro c hc
        have hc' : inSearchPrefix dec (M + 1) raw (c.val + 1) := by
          refine ⟨Nat.succ_lt_succ hc.1, fun j hj => ?_⟩
          cases j with
          | zero => exact hd0
          | succ j' => exact hc.2 j' (Nat.lt_of_succ_lt_succ hj)
        have hEq := hag c.succ hc'
        simp only [Fin.val_succ] at hEq
        rwa [show start + (c.val + 1) = (start + 1) + c.val by omega] at hEq
      rw [ih (start + 1) (fun i => raw i.succ) hagTail]
      cases firstSome dec M (fun i => raw i.succ) with
      | none => rfl
      | some p =>
        change some ((start + 1) + p.1, p.2) = some (start + (p.1 + 1), p.2)
        congr 1; exact Prod.ext (by omega) rfl

/-- Overlay `raw : Fin M → BitVec 256` onto table `g : D → BitVec 256` at `qAt (start + i)` for
    all `i` up to (and including) the first index decoding to `some`. -/
def overlaySearchAux {β : Type} (dec : BitVec 256 → Option β) (qAt : Nat → Query)
    (D : Finset Query) :
    (M start : Nat) → (Fin M → BitVec 256) → (D → BitVec 256) → (D → BitVec 256)
  | 0, _, _, g => g
  | M + 1, start, raw, g =>
      let y := raw 0
      let g' := if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g
      match dec y with
      | some _ => g'
      | none => overlaySearchAux dec qAt D M (start + 1) (fun i => raw i.succ) g'

private theorem overlaySearchAux_update_comm {β : Type} (dec : BitVec 256 → Option β)
    (qAt : Nat → Query) (D : Finset Query) (q0 : D) (y : BitVec 256) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256) (g : D → BitVec 256),
      (∀ i : Fin M, qAt (start + i.val) ≠ q0.val) →
      overlaySearchAux dec qAt D M start raw (Function.update g q0 y) =
        Function.update (overlaySearchAux dec qAt D M start raw g) q0 y := by
  intro M
  induction M with
  | zero => intro _ _ _ _; rfl
  | succ M ih =>
    intro start raw g hne
    unfold overlaySearchAux; dsimp only
    have hne0 : qAt start ≠ q0.val := by simpa using hne 0
    have hstep :
        (if h : qAt start ∈ D then Function.update (Function.update g q0 y) ⟨qAt start, h⟩ (raw 0)
          else Function.update g q0 y) =
        Function.update (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q0 y := by
      by_cases hmem : qAt start ∈ D
      · rw [dif_pos hmem, dif_pos hmem]
        have hqne : q0 ≠ (⟨qAt start, hmem⟩ : D) := fun he => hne0 (congrArg Subtype.val he).symm
        exact Function.update_comm hqne y (raw 0) g
      · rw [dif_neg hmem, dif_neg hmem]
    rw [hstep]
    cases dec (raw 0) with
    | some _ => rfl
    | none =>
      exact ih (start + 1) (fun i => raw i.succ) _ (fun i => by
        have := hne i.succ; simp only [Fin.val_succ] at this
        rwa [show start + (i.val + 1) = (start + 1) + i.val by omega] at this)

theorem overlaySearchAux_apply_of_not_range {β : Type} (dec : BitVec 256 → Option β)
    (qAt : Nat → Query) (D : Finset Query) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256) (g : D → BitVec 256) (q : D),
      (∀ i : Fin M, q.val ≠ qAt (start + i.val)) →
      overlaySearchAux dec qAt D M start raw g q = g q := by
  intro M
  induction M with
  | zero => intro _ _ _ _ _; rfl
  | succ M ih =>
    intro start raw g q hne
    unfold overlaySearchAux; dsimp only
    have hne0 : q.val ≠ qAt start := by simpa using hne 0
    have hg' : (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q = g q := by
      by_cases hmem : qAt start ∈ D
      · rw [dif_pos hmem]
        have hqne : q ≠ ⟨qAt start, hmem⟩ := fun he => hne0 (congrArg Subtype.val he)
        exact Function.update_of_ne hqne (raw 0) g
      · rw [dif_neg hmem]
    cases dec (raw 0) with
    | some _ => exact hg'
    | none =>
      dsimp only
      rw [ih (start + 1) (fun i => raw i.succ) _ q (fun i => by
        have := hne i.succ; simp only [Fin.val_succ] at this
        rwa [show start + (i.val + 1) = (start + 1) + i.val by omega] at this), hg']

theorem overlaySearchAux_apply_eq {β : Type} (dec : BitVec 256 → Option β)
    (qAt : Nat → Query) (D : Finset Query) :
    ∀ (M start : Nat) (raw : Fin M → BitVec 256) (g : D → BitVec 256)
      (_hinj : ∀ i j : Fin M, qAt (start + i.val) = qAt (start + j.val) → i = j)
      (q : D),
      overlaySearchAux dec qAt D M start raw g q =
        letI := Classical.propDecidable
        if h : ∃ c : Fin M, inSearchPrefix dec M raw c.val ∧ q.val = qAt (start + c.val) then
          raw (Classical.choose h)
        else g q := by
  classical
  intro M
  induction M with
  | zero =>
    intro start raw g _ q
    simp [overlaySearchAux]
  | succ M ih =>
    intro start raw g hinj q
    unfold overlaySearchAux; dsimp only
    by_cases hq0 : q.val = qAt start
    · have hmem : qAt start ∈ D := hq0 ▸ q.property
      have hqEq : q = ⟨qAt start, hmem⟩ := Subtype.ext hq0
      have hex : ∃ c : Fin (M + 1), inSearchPrefix dec (M + 1) raw c.val ∧ q.val = qAt (start + c.val) :=
        ⟨0, ⟨Nat.zero_lt_succ M, fun _ h => absurd h (Nat.not_lt_zero _)⟩, by simpa using hq0⟩
      have hch0 : Classical.choose hex = 0 := by
        have hspec := (Classical.choose_spec hex).2
        have heq : qAt (start + (Classical.choose hex).val) = qAt (start + 0) := by
          simpa using hspec.symm.trans hq0
        exact hinj _ 0 heq
      rw [dif_pos hex, hch0]
      have hstep : (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q = raw 0 := by
        rw [dif_pos hmem, hqEq, Function.update_self]
      cases dec (raw 0) with
      | some _ => exact hstep
      | none =>
        dsimp only
        rw [overlaySearchAux_apply_of_not_range dec qAt D M (start + 1) (fun i => raw i.succ) _ q (fun i heq => by
          have : qAt (start + 0) = qAt (start + (i.val + 1)) := by
            rw [Nat.add_zero, ← hq0, heq]; congr 1; omega
          have := hinj 0 i.succ this
          exact Fin.succ_ne_zero i this.symm), hstep]
    · have hg' : (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ (raw 0) else g) q = g q := by
        by_cases hmem : qAt start ∈ D
        · rw [dif_pos hmem]
          have hqne : q ≠ ⟨qAt start, hmem⟩ := fun he => hq0 (congrArg Subtype.val he)
          exact Function.update_of_ne hqne (raw 0) g
        · rw [dif_neg hmem]
      cases hd0 : dec (raw 0) with
      | some b =>
        dsimp only
        have hnot : ¬ ∃ c : Fin (M + 1), inSearchPrefix dec (M + 1) raw c.val ∧ q.val = qAt (start + c.val) := by
          rintro ⟨c, hcPref, hcEq⟩
          cases c using Fin.cases with
          | zero => exact hq0 (by simpa using hcEq)
          | succ j =>
            have h0 := hcPref.2 0 (Nat.zero_lt_succ j.val)
            rw [show (⟨0, lt_trans (Nat.zero_lt_succ j.val) hcPref.1⟩ : Fin (M + 1)) = 0 from rfl, hd0] at h0
            cases h0
        rw [dif_neg hnot, hg']
      | none =>
        dsimp only
        have hinjTail : ∀ i j : Fin M, qAt ((start + 1) + i.val) = qAt ((start + 1) + j.val) → i = j := by
          intro i j heq
          have heq' : qAt (start + (i.val + 1)) = qAt (start + (j.val + 1)) := by
            simpa only [show start + (i.val + 1) = (start + 1) + i.val by omega,
                        show start + (j.val + 1) = (start + 1) + j.val by omega] using heq
          exact Fin.succ_injective _ (hinj i.succ j.succ heq')
        rw [ih (start + 1) (fun i => raw i.succ) _ hinjTail q, hg']
        have hiff :
            (∃ c : Fin M, inSearchPrefix dec M (fun i => raw i.succ) c.val ∧ q.val = qAt ((start + 1) + c.val)) ↔
            (∃ c : Fin (M + 1), inSearchPrefix dec (M + 1) raw c.val ∧ q.val = qAt (start + c.val)) := by
          constructor
          · rintro ⟨c, hcPref, hcEq⟩
            refine ⟨c.succ, ⟨Nat.succ_lt_succ hcPref.1, fun k hk => ?_⟩, by
              simp only [Fin.val_succ]
              rwa [show start + (c.val + 1) = (start + 1) + c.val by omega]⟩
            cases k with
            | zero => exact hd0
            | succ k' => exact hcPref.2 k' (Nat.lt_of_succ_lt_succ hk)
          · rintro ⟨c, hcPref, hcEq⟩
            cases c using Fin.cases with
            | zero => exact absurd (by simpa using hcEq) hq0
            | succ j =>
              simp only [Fin.val_succ] at hcEq
              refine ⟨j, ⟨Nat.lt_of_succ_lt_succ hcPref.1, fun k hk => hcPref.2 (k + 1) (Nat.succ_lt_succ hk)⟩, ?_⟩
              rwa [show (start + 1) + j.val = start + (j.val + 1) by omega]
        by_cases hEx : ∃ c : Fin M, inSearchPrefix dec M (fun i => raw i.succ) c.val ∧ q.val = qAt ((start + 1) + c.val)
        · have hEx' := hiff.mp hEx
          rw [dif_pos hEx, dif_pos hEx']
          have hSpec1 := (Classical.choose_spec hEx).2
          have hSpec2 := (Classical.choose_spec hEx').2
          have hEqC : (Classical.choose hEx).succ = Classical.choose hEx' := by
            apply hinj
            simp only [Fin.val_succ]
            rw [show start + ((Classical.choose hEx).val + 1) = (start + 1) + (Classical.choose hEx).val by omega]
            exact hSpec1.symm.trans hSpec2
          rw [← hEqC]
        · rw [dif_neg hEx, dif_neg (mt hiff.mpr hEx)]

/-- **Search-overlay absorption law**: overlaying a prefix-stopped search sequence `raw ← sampleVec M`
    onto `g ← tableDraw D` along any injective family `qAt` preserves `tableDraw D`. -/
theorem overlaySearch_law {α β : Type} (dec : BitVec 256 → Option β) (qAt : Nat → Query)
    (D : Finset Query) :
    ∀ (M start : Nat)
      (_hinj : ∀ i j : Fin M, qAt (start + i.val) = qAt (start + j.val) → i = j)
      (k : (D → BitVec 256) → ProbComp α),
      𝒮[sampleVec M >>= fun raw => tableDraw D >>= fun g =>
        k (overlaySearchAux dec qAt D M start raw g)] =
      𝒮[tableDraw D >>= k] := by
  intro M
  induction M with
  | zero =>
    intro start _ k
    simp [sampleVec, overlaySearchAux]
  | succ M ih =>
    intro start hinj k
    simp only [sampleVec, bind_assoc, pure_bind]
    have hinner : ∀ (y : BitVec 256),
        𝒮[sampleVec M >>= fun tail => tableDraw D >>= fun g =>
          k (overlaySearchAux dec qAt D (M + 1) start (Fin.cons y tail) g)] =
        𝒮[tableDraw D >>= fun g =>
          k (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g)] := by
      intro y
      have hcons : ∀ (tail : Fin M → BitVec 256) (g : D → BitVec 256),
          overlaySearchAux dec qAt D (M + 1) start (Fin.cons y tail) g =
          match dec y with
          | some _ => if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g
          | none => overlaySearchAux dec qAt D M (start + 1) tail
              (if h : qAt start ∈ D then Function.update g ⟨qAt start, h⟩ y else g) := by
        intro tail g; simp [overlaySearchAux]
      simp_rw [hcons]
      cases dec y with
      | some _ =>
        dsimp only
        exact evalSPMF_bind_const_of_probFailure_zero (sampleVec M) (probFailure_sampleVec M) _
      | none =>
        dsimp only
        have hinjTail : ∀ i j : Fin M, qAt ((start + 1) + i.val) = qAt ((start + 1) + j.val) → i = j := by
          intro i j heq
          have heq' : qAt (start + (i.val + 1)) = qAt (start + (j.val + 1)) := by
            simpa only [show start + (i.val + 1) = (start + 1) + i.val by omega,
                        show start + (j.val + 1) = (start + 1) + j.val by omega] using heq
          exact Fin.succ_injective _ (hinj i.succ j.succ heq')
        by_cases hmem : qAt start ∈ D
        · simp only [hmem, ↓reduceDIte]
          have hcomm : ∀ (tail : Fin M → BitVec 256) (g : D → BitVec 256),
              overlaySearchAux dec qAt D M (start + 1) tail (Function.update g ⟨qAt start, hmem⟩ y) =
              Function.update (overlaySearchAux dec qAt D M (start + 1) tail g) ⟨qAt start, hmem⟩ y := by
            intro tail g
            apply overlaySearchAux_update_comm
            intro i heq
            have : qAt (start + (i.val + 1)) = qAt (start + 0) := by
              simpa [show start + (i.val + 1) = (start + 1) + i.val by omega] using heq
            exact Fin.succ_ne_zero i (hinj i.succ 0 this)
          simp_rw [hcomm]
          exact ih (start + 1) hinjTail (fun g => k (Function.update g ⟨qAt start, hmem⟩ y))
        · simp only [hmem, ↓reduceDIte]
          exact ih (start + 1) hinjTail k
    have hstep := evalSPMF_bind_congr' ($ᵗ BitVec 256 : ProbComp (BitVec 256)) hinner
    rw [hstep]
    by_cases hmem : qAt start ∈ D
    · simp only [hmem, ↓reduceDIte]
      exact tableDraw_update_absorb D (qAt start) hmem k
    · simp only [hmem, ↓reduceDIte]
      exact evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 256) (by simp) _

/-- Replace the first decoding entry of `raw : Fin M → BitVec 256` with `reencode (raw c0) b`. -/
def patchAt {β : Type} (dec : BitVec 256 → Option β) (reencode : BitVec 256 → β → BitVec 256) :
    (M : Nat) → (Fin M → BitVec 256) → β → (Fin M → BitVec 256)
  | 0, raw, _ => raw
  | M + 1, raw, b =>
      match dec (raw 0) with
      | some _ => Fin.cons (reencode (raw 0) b) (fun i => raw i.succ)
      | none => Fin.cons (raw 0) (patchAt dec reencode M (fun i => raw i.succ) b)

theorem firstSome_patchAt {β : Type} (dec : BitVec 256 → Option β)
    (reencode : BitVec 256 → β → BitVec 256)
    (hre : ∀ y b b0, dec y = some b0 → dec (reencode y b) = some b) :
    ∀ (M : Nat) (raw : Fin M → BitVec 256) (b : β),
      firstSome dec M (patchAt dec reencode M raw b) =
        (fun p => (p.1, b)) <$> firstSome dec M raw := by
  intro M
  induction M with
  | zero => intro _ _; rfl
  | succ M ih =>
    intro raw b
    unfold patchAt firstSome
    cases h0 : dec (raw 0) with
    | some b0 =>
      simp only [Fin.cons_zero, hre (raw 0) b b0 h0]
      rfl
    | none =>
      simp only [Fin.cons_zero, Fin.cons_succ, h0]
      rw [ih (fun i => raw i.succ) b]
      cases firstSome dec M (fun i => raw i.succ) <;> rfl

theorem inSearchPrefix_patchAt_iff {β : Type} (dec : BitVec 256 → Option β)
    (reencode : BitVec 256 → β → BitVec 256)
    (hre : ∀ y b b0, dec y = some b0 → dec (reencode y b) = some b)
    (M : Nat) (raw : Fin M → BitVec 256) (b : β) (c : Nat) :
    inSearchPrefix dec M (patchAt dec reencode M raw b) c ↔ inSearchPrefix dec M raw c := by
  have hfs := firstSome_patchAt dec reencode hre M raw b
  cases hf : firstSome dec M raw with
  | none =>
    rw [hf] at hfs
    rw [(firstSome_none_spec dec M _ hfs).2, (firstSome_none_spec dec M raw hf).2]
  | some p =>
    rcases p with ⟨c0, b0⟩
    rw [hf] at hfs
    obtain ⟨_, _, _, h1⟩ := firstSome_some_spec dec M _ c0 b hfs
    obtain ⟨_, _, _, h2⟩ := firstSome_some_spec dec M raw c0 b0 hf
    rw [h1, h2]

/-- **Generic search-target patching law** (symbolic in `M`): patching the first decoding entry of
    `raw ← sampleVec M` with an independent target `b ← sampleB` preserves `sampleVec M`. -/
theorem patchAt_law {β : Type} (dec : BitVec 256 → Option β)
    (reencode : BitVec 256 → β → BitVec 256) (sampleB : ProbComp β)
    (hsamp : Pr[⊥ | sampleB] = 0)
    (hsingle : 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => sampleB >>= fun b =>
      pure (match dec y with | none => y | some _ => reencode y b)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))]) :
    ∀ M : Nat,
      𝒮[sampleVec M >>= fun raw => sampleB >>= fun b => pure (patchAt dec reencode M raw b)] =
        𝒮[sampleVec M] := by
  intro M
  induction M with
  | zero =>
    simp only [sampleVec, pure_bind, patchAt]
    exact evalSPMF_bind_const_of_probFailure_zero sampleB hsamp _
  | succ M ih =>
    simp only [sampleVec, bind_assoc, pure_bind]
    have hinner : ∀ (y : BitVec 256),
        𝒮[sampleVec M >>= fun tail => sampleB >>= fun b =>
          pure (patchAt dec reencode (M + 1) (Fin.cons y tail) b)] =
        𝒮[sampleB >>= fun b => sampleVec M >>= fun tail =>
          pure (Fin.cons (match dec y with | none => y | some _ => reencode y b) tail)] := by
      intro y
      unfold patchAt
      simp only [Fin.cons_zero, Fin.cons_succ]
      cases dec y with
      | some b0 =>
        exact evalSPMF_bind_bind_swap _ _ _
      | none =>
        have h1 : 𝒮[sampleVec M >>= fun tail => sampleB >>= fun b =>
            pure (Fin.cons (α := fun _ => BitVec 256) y (patchAt dec reencode M tail b))] =
            𝒮[sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail)] := by
          simpa only [bind_assoc, pure_bind] using
            evalSPMF_bind_left ih (fun t => pure (Fin.cons (α := fun _ => BitVec 256) y t))
        rw [h1]
        symm; dsimp only
        exact evalSPMF_bind_const_of_probFailure_zero sampleB hsamp _
    rw [evalSPMF_bind_congr' _ hinner]
    simpa only [bind_assoc, pure_bind] using
      evalSPMF_bind_left hsingle (fun y => sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail))

/-! #### 4b (cont.). Concrete `H_msg` and `H_wots` Patching Laws -/

/-- Valid Method-B WOTS+C codewords at HT layer `l` (`wotsValid l v`). -/
abbrev ValidWots (l : Nat) := { v : WotsDigits // wotsValid l v }

noncomputable def validWotsEquiv (l : Nat) : ValidWots l ≃ Fin ((N_HT l - 1) + 1) := by
  classical
  have hcard : Fintype.card (ValidWots l) = (N_HT l - 1) + 1 := by
    rw [Fintype.card_subtype]
    have hpos : (N_HT l - 1) + 1 = N_HT l :=
      Nat.sub_add_cancel (by unfold N_HT; split_ifs <;> decide)
    rw [hpos]
    convert Codebook.card_validWots l
  exact Fintype.equivFinOfCardEq hcard

noncomputable def sampleValidWots (l : Nat) : ProbComp (ValidWots l) :=
  (validWotsEquiv l).symm <$> ($ᵗ Fin ((N_HT l - 1) + 1) : ProbComp (Fin ((N_HT l - 1) + 1)))

@[simp] theorem probFailure_sampleValidWots (l : Nat) : Pr[⊥ | sampleValidWots l] = 0 := by
  simp [sampleValidWots]

theorem probOutput_sampleValidWots (l : Nat) (v : ValidWots l) :
    Pr[= v | sampleValidWots l] = (N_HT l : ENNReal)⁻¹ := by
  unfold sampleValidWots
  conv_lhs => rw [← (validWotsEquiv l).symm_apply_apply v]
  rw [probOutput_map_injective _ (validWotsEquiv l).symm.injective ((validWotsEquiv l) v)]
  simp only [probOutput_uniformSample, Fintype.card_fin]
  have hpos : (N_HT l - 1) + 1 = N_HT l :=
    Nat.sub_add_cancel (by unfold N_HT; split_ifs <;> decide)
  rw [hpos]

/-- Split/merge helpers on `Fin M → BitVec 256` for prefix `k ≤ M` (uniform `htSearchCap` vs `M_WOTS`). -/
def vecPrefix {M : Nat} (k : Nat) (hk : k ≤ M) (raw : Fin M → BitVec 256) : Fin k → BitVec 256 :=
  fun i => raw ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

def vecPatch {M : Nat} (k : Nat) (_hk : k ≤ M) (raw : Fin M → BitVec 256)
    (p : Fin k → BitVec 256) : Fin M → BitVec 256 :=
  fun i => if hi : i.val < k then p ⟨i.val, hi⟩ else raw i

def vecMerge {M : Nat} (k : Nat) (hk : k ≤ M) (a : Fin k → BitVec 256)
    (b : Fin (M - k) → BitVec 256) : Fin M → BitVec 256 :=
  fun i => if hi : i.val < k then a ⟨i.val, hi⟩ else b ⟨i.val - k, by omega⟩

@[simp] theorem vecPrefix_vecPatch {M : Nat} (k : Nat) (hk : k ≤ M)
    (raw : Fin M → BitVec 256) (p : Fin k → BitVec 256) :
    vecPrefix k hk (vecPatch k hk raw p) = p := by
  funext i; simp [vecPrefix, vecPatch, i.isLt]

@[simp] theorem vecPrefix_vecMerge {M : Nat} (k : Nat) (hk : k ≤ M)
    (a : Fin k → BitVec 256) (b : Fin (M - k) → BitVec 256) :
    vecPrefix k hk (vecMerge k hk a b) = a := by
  funext i; simp [vecPrefix, vecMerge, i.isLt]

@[simp] theorem vecPatch_vecMerge {M : Nat} (k : Nat) (hk : k ≤ M)
    (a p : Fin k → BitVec 256) (b : Fin (M - k) → BitVec 256) :
    vecPatch k hk (vecMerge k hk a b) p = vecMerge k hk p b := by
  funext i; dsimp only [vecPatch, vecMerge]; split_ifs <;> rfl

private theorem sampleVec_cast {n m : Nat} (h : n = m) :
    𝒮[sampleVec n] =
    𝒮[sampleVec m >>= fun b => pure (fun r => b (Fin.cast h r))] := by
  subst h; simp

theorem sampleVec_split_merge : ∀ (k M : Nat) (hk : k ≤ M),
    𝒮[sampleVec k >>= fun a => sampleVec (M - k) >>= fun b => pure (vecMerge k hk a b)] =
      𝒮[sampleVec M] := by
  intro k
  induction k with
  | zero =>
    intro M _
    simp only [sampleVec, Nat.sub_zero, pure_bind]
    have hme : ∀ b : Fin M → BitVec 256, vecMerge 0 (Nat.zero_le M) Fin.elim0 b = b := by
      intro b; funext i; simp [vecMerge]
    simp_rw [hme, bind_pure]
  | succ k ih =>
    intro M hk
    cases M with
    | zero => omega
    | succ M' =>
      have hk' : k ≤ M' := by omega
      have hsub : (M' + 1) - (k + 1) = M' - k := by omega
      have hCons : ∀ (y : BitVec 256) (a : Fin k → BitVec 256) (b : Fin (M' - k) → BitVec 256),
          vecMerge (k + 1) hk (Fin.cons y a) (fun r => b (Fin.cast hsub r)) =
            Fin.cons y (vecMerge k hk' a b) := by
        intro y a b; funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp [vecMerge, Fin.cons_zero]
        · simp only [vecMerge, Fin.val_succ, Fin.cons_succ]
          by_cases hj : j.val < k
          · have hj1 : j.val + 1 < k + 1 := by omega
            rw [dif_pos hj1, dif_pos hj]; rfl
          · have hj1 : ¬ (j.val + 1 < k + 1) := by omega
            rw [dif_neg hj1, dif_neg hj]
            exact congrArg b (Fin.ext (by simp))
      have hcast :
          𝒮[sampleVec ((M' + 1) - (k + 1))] =
          𝒮[sampleVec (M' - k) >>= fun b => pure (fun r => b (Fin.cast hsub r))] :=
        sampleVec_cast hsub
      simp only [sampleVec, bind_assoc, pure_bind]
      apply evalSPMF_bind_congr' _; intro y
      calc
        𝒮[sampleVec k >>= fun a => sampleVec ((M' + 1) - (k + 1)) >>= fun b =>
            pure (vecMerge (k + 1) hk (Fin.cons y a) b)]
          = 𝒮[sampleVec k >>= fun a => sampleVec (M' - k) >>= fun b =>
              pure (Fin.cons y (vecMerge k hk' a b))] := by
            apply evalSPMF_bind_congr' _; intro a
            rw [evalSPMF_bind_left hcast]
            simp only [bind_assoc, pure_bind]
            apply evalSPMF_bind_congr' _; intro b
            rw [hCons y a b]
        _ = 𝒮[(sampleVec k >>= fun a => sampleVec (M' - k) >>= fun b =>
              pure (vecMerge k hk' a b)) >>= fun t => pure (Fin.cons y t)] := by
            simp only [bind_assoc, pure_bind]
        _ = 𝒮[sampleVec M' >>= fun tail => pure (Fin.cons y tail)] :=
            evalSPMF_bind_left (ih M' hk') _

theorem sampleVec_prefix_map {α : Type} {M : Nat} (k : Nat) (hk : k ≤ M)
    (f : (Fin k → BitVec 256) → ProbComp α) :
    𝒮[sampleVec M >>= fun raw => f (vecPrefix k hk raw)] = 𝒮[sampleVec k >>= f] := by
  rw [← evalSPMF_bind_left (sampleVec_split_merge k M hk)]
  simp only [bind_assoc, pure_bind, vecPrefix_vecMerge]
  apply evalSPMF_bind_congr' _; intro a
  exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleVec _) _

private theorem encodeGoodHMsg_extract_bg (a : BitVec 256) (h : (decodeHMsg a).isSome = true) :
    encodeGoodHMsg ((decodeHMsg a).get h) (extractHMsgFiber a h) = a :=
  congrArg Subtype.val (decodeHMsgEquiv.left_inv ⟨a, h⟩)

private theorem extractHMsgFiber_encode_bg (gd : GoodDigest) (fb : HMsgFiber)
    (h : (decodeHMsg (encodeGoodHMsg gd fb)).isSome = true) :
    extractHMsgFiber (encodeGoodHMsg gd fb) h = fb :=
  congrArg Prod.snd (decodeHMsgEquiv.right_inv (gd, fb))

/-- Re-encode a 256-bit `H_msg` answer by replacing its decoded `GoodDigest` while preserving its `HMsgFiber`. -/
noncomputable def reencodeHMsg (y : BitVec 256) (gd : GoodDigest) : BitVec 256 :=
  if hy : (decodeHMsg y).isSome = true then
    encodeGoodHMsg gd (extractHMsgFiber y hy)
  else y

theorem decodeHMsg_reencodeHMsg (y : BitVec 256) (gd gd0 : GoodDigest)
    (hy : decodeHMsg y = some gd0) :
    decodeHMsg (reencodeHMsg y gd) = some gd := by
  have his : (decodeHMsg y).isSome = true := by rw [hy]; rfl
  unfold reencodeHMsg
  rw [dif_pos his]
  exact decodeHMsg_encodeGoodHMsg gd _

theorem patchFts_law (M : Nat) :
    𝒮[sampleVec M >>= fun raw => sampleGoodDigest >>= fun gd =>
      pure (patchAt decodeHMsg reencodeHMsg M raw gd)] =
    𝒮[sampleVec M] := by
  apply patchAt_law decodeHMsg reencodeHMsg sampleGoodDigest BgsOccupancy.probFailure_sampleGoodDigest
  apply evalSPMF_ext; intro z
  rw [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 256]
  have hu256 : ∀ y : BitVec 256, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((2 ^ 256 : Nat) : ENNReal)⁻¹ :=
    fun y => by rw [probOutput_uniformSample, card_bitVec_any 256]
  simp_rw [hu256]
  cases hz : decodeHMsg z with
  | none =>
    trans (∑' y : BitVec 256, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * if y = z then 1 else 0)
    · apply tsum_congr; intro y; congr 1
      cases hy : decodeHMsg y with
      | none =>
        dsimp only
        rw [probOutput_bind_eq_tsum]
        by_cases hyz : y = z
        · subst hyz
          simp only [probOutput_pure, ↓reduceIte, mul_one,
            tsum_probOutput_of_probFailure_zero sampleGoodDigest BgsOccupancy.probFailure_sampleGoodDigest]
        · rw [if_neg hyz]
          exact ENNReal.tsum_eq_zero.mpr fun gd => by rw [probOutput_pure, if_neg (Ne.symm hyz), mul_zero]
      | some gd0 =>
        dsimp only
        have hne : ∀ gd : GoodDigest, z ≠ reencodeHMsg y gd := fun gd heq => by
          have := decodeHMsg_reencodeHMsg y gd gd0 hy
          rw [← heq, hz] at this
          cases this
        have hyz : y ≠ z := fun heq => by rw [heq, hz] at hy; cases hy
        rw [if_neg hyz, probOutput_bind_eq_tsum]
        exact ENNReal.tsum_eq_zero.mpr fun gd => by rw [probOutput_pure, if_neg (hne gd), mul_zero]
    rw [tsum_eq_single z (fun y hy => by simp [hy])]
    simp
  | some gdZ =>
    have hisZ : (decodeHMsg z).isSome = true := by rw [hz]; rfl
    let fbZ : HMsgFiber := extractHMsgFiber z hisZ
    let H : BitVec 256 → ENNReal := fun y =>
      if h : (decodeHMsg y).isSome = true then
        if extractHMsgFiber y h = fbZ then Pr[= gdZ | sampleGoodDigest] else 0
      else 0
    have hL_pt : ∀ y : BitVec 256,
        Pr[= z | sampleGoodDigest >>= fun gd => pure (if (decodeHMsg y).isSome then reencodeHMsg y gd else y)] = H y := by
      intro y
      cases hy : decodeHMsg y with
      | none =>
        dsimp only [H]
        have hisN : (decodeHMsg y).isSome = false := by rw [hy]; rfl
        have hyz : z ≠ y := fun heq => by rw [← heq, hz] at hy; cases hy
        rw [dif_neg (by rw [hisN]; decide)]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, probOutput_bind_eq_tsum]
        exact ENNReal.tsum_eq_zero.mpr fun gd => by rw [probOutput_pure, if_neg hyz, mul_zero]
      | some gdY =>
        have hisY : (decodeHMsg y).isSome = true := by rw [hy]; rfl
        dsimp only [H]
        rw [dif_pos hisY]
        simp only [Option.isSome_some, ↓reduceIte, probOutput_bind_eq_tsum]
        by_cases hfb : extractHMsgFiber y hisY = fbZ
        · rw [if_pos hfb, tsum_eq_single gdZ]
          · have hre : reencodeHMsg y gdZ = z := by
              unfold reencodeHMsg
              rw [dif_pos hisY, hfb]
              have heqZ : Option.get _ hisZ = gdZ := Option.some.inj ((Option.some_get hisZ).trans hz)
              rw [← heqZ]
              exact encodeGoodHMsg_extract_bg z hisZ
            simp only [hre, probOutput_pure, ↓reduceIte, mul_one]
          · intro gd hne
            have hnez : z ≠ reencodeHMsg y gd := fun heq => by
              have hd := decodeHMsg_reencodeHMsg y gd gdY hy
              rw [← heq, hz] at hd
              exact hne (Option.some.inj hd).symm
            rw [probOutput_pure, if_neg hnez, mul_zero]
        · rw [if_neg hfb]
          refine ENNReal.tsum_eq_zero.mpr fun gd => ?_
          have hnez : z ≠ reencodeHMsg y gd := fun heq => by
            unfold reencodeHMsg at heq
            rw [dif_pos hisY] at heq
            have hdecE : (decodeHMsg (encodeGoodHMsg gd (extractHMsgFiber y hisY))).isSome = true := by
              rw [decodeHMsg_encodeGoodHMsg]; rfl
            have hd1 := extractHMsgFiber_encode_bg gd (extractHMsgFiber y hisY) hdecE
            have hsame : extractHMsgFiber z hisZ =
                extractHMsgFiber (encodeGoodHMsg gd (extractHMsgFiber y hisY)) hdecE := by
              cases heq; rfl
            exact hfb (hsame.trans hd1).symm
          rw [probOutput_pure, if_neg hnez, mul_zero]
    trans (∑' y : BitVec 256, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H y)
    · apply tsum_congr; intro y; rw [← hL_pt y]
      cases decodeHMsg y <;> rfl
    have hzero : ∀ y : BitVec 256, y ∉ { a : BitVec 256 | (decodeHMsg a).isSome = true } →
        ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H y = 0 := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      simp [H, hy]
    have hind : (∑' y : BitVec 256, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H y) =
        ∑' y : { a : BitVec 256 // (decodeHMsg a).isSome = true },
          ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H y.1 := by
      refine (tsum_subtype_eq_of_support_subset (s := { a : BitVec 256 | (decodeHMsg a).isSome = true }) ?_).symm
      intro y hy
      by_contra hn
      exact hy (hzero y hn)
    rw [hind, ← Equiv.tsum_eq decodeHMsgEquiv.symm, ENNReal.tsum_prod']
    have hinner : ∀ gd0 : GoodDigest,
        (∑' fb : HMsgFiber, ((2 ^ 256 : Nat) : ENNReal)⁻¹ *
          H (decodeHMsgEquiv.symm (gd0, fb)).1) =
        ((2 ^ 256 : Nat) : ENNReal)⁻¹ * Pr[= gd0 | sampleGoodDigest] := by
      intro gd0
      rw [tsum_eq_single fbZ]
      · have hdec : (decodeHMsg (encodeGoodHMsg gd0 fbZ)).isSome = true := by
          rw [decodeHMsg_encodeGoodHMsg gd0 fbZ]; rfl
        have heqf : extractHMsgFiber (encodeGoodHMsg gd0 fbZ) hdec = fbZ :=
          extractHMsgFiber_encode_bg gd0 fbZ hdec
        change ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H (encodeGoodHMsg gd0 fbZ) =
          ((2 ^ 256 : Nat) : ENNReal)⁻¹ * Pr[= gd0 | sampleGoodDigest]
        dsimp only [H]
        rw [dif_pos hdec, if_pos heqf,
          BgsOccupancy.probOutput_sampleGoodDigest gdZ, BgsOccupancy.probOutput_sampleGoodDigest gd0]
      · intro fb hne
        have hdec : (decodeHMsg (encodeGoodHMsg gd0 fb)).isSome = true := by
          rw [decodeHMsg_encodeGoodHMsg gd0 fb]; rfl
        have heqf : extractHMsgFiber (encodeGoodHMsg gd0 fb) hdec = fb :=
          extractHMsgFiber_encode_bg gd0 fb hdec
        change ((2 ^ 256 : Nat) : ENNReal)⁻¹ * H (encodeGoodHMsg gd0 fb) = 0
        dsimp only [H]
        rw [dif_pos hdec, if_neg (by rw [heqf]; exact hne), mul_zero]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_left,
      tsum_probOutput_of_probFailure_zero sampleGoodDigest BgsOccupancy.probFailure_sampleGoodDigest, mul_one]

/-- Re-encode a 256-bit `H_wots` answer at layer `l` by replacing its low 128 bits with `encodeWots l v.1`. -/
def reencodeWots (l : Nat) (y : BitVec 256) (v : ValidWots l) : BitVec 256 :=
  combinePrfAns (encodeWots l v.1) (y.extractLsb' 128 128)

/-- Variant of `decodeWots l` returning `Option (ValidWots l)`. -/
def decodeValidWots (l : Nat) (y : BitVec 256) : Option (ValidWots l) :=
  match h : decodeWots l y with
  | none => none
  | some w => some ⟨w, ((decodeWots_some_iff l y w).mp h).2⟩

theorem decodeValidWots_eq_none_iff (l : Nat) (y : BitVec 256) :
    decodeValidWots l y = none ↔ decodeWots l y = none := by
  unfold decodeValidWots
  split <;> simp_all

theorem decodeValidWots_eq_some_iff (l : Nat) (y : BitVec 256) (v : ValidWots l) :
    decodeValidWots l y = some v ↔ decodeWots l y = some v.1 := by
  unfold decodeValidWots
  split
  · next h => simp [h]
  · next w h =>
    simp only [h, Option.some.injEq]
    exact ⟨fun hv => congrArg Subtype.val hv, fun hw => Subtype.ext hw⟩

theorem decodeValidWots_reencodeWots (l : Nat) (y : BitVec 256) (v v0 : ValidWots l)
    (_hy : decodeValidWots l y = some v0) :
    decodeValidWots l (reencodeWots l y v) = some v := by
  rw [decodeValidWots_eq_some_iff, decodeWots_some_iff]
  unfold reencodeWots
  exact ⟨extractLo_combinePrfAns _ _, v.2⟩

theorem firstSome_decodeWots_eq_map (l : Nat) (M : Nat) (raw : Fin M → BitVec 256) :
    firstSome (decodeWots l) M raw = (fun p => (p.1, p.2.1)) <$> firstSome (decodeValidWots l) M raw := by
  induction M with
  | zero => rfl
  | succ M ih =>
    unfold firstSome
    cases h : decodeWots l (raw 0) with
    | none =>
      have hv : decodeValidWots l (raw 0) = none := (decodeValidWots_eq_none_iff l _).mpr h
      rw [hv, ih (fun i => raw i.succ)]
      cases firstSome (decodeValidWots l) M (fun i => raw i.succ) <;> rfl
    | some w =>
      have hv : decodeValidWots l (raw 0) = some ⟨w, ((decodeWots_some_iff l _ _).mp h).2⟩ :=
        (decodeValidWots_eq_some_iff l _ _).mpr h
      rw [hv]; rfl

theorem inSearchPrefix_decodeWots_iff (l : Nat) (M : Nat) (raw : Fin M → BitVec 256) (c : Nat) :
    inSearchPrefix (decodeWots l) M raw c ↔ inSearchPrefix (decodeValidWots l) M raw c := by
  unfold inSearchPrefix
  apply exists_congr; intro hc
  apply forall_congr'; intro c'
  apply forall_congr'; intro hc'
  exact (decodeValidWots_eq_none_iff l _).symm

theorem patchWots_law (l : Nat) (M : Nat) :
    𝒮[sampleVec M >>= fun raw => sampleValidWots l >>= fun v =>
      pure (patchAt (decodeValidWots l) (reencodeWots l) M raw v)] =
    𝒮[sampleVec M] := by
  apply patchAt_law (decodeValidWots l) (reencodeWots l) (sampleValidWots l) (probFailure_sampleValidWots l)
  apply evalSPMF_ext; intro z
  rw [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 256]
  have hu256 : ∀ y : BitVec 256, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((2 ^ 256 : Nat) : ENNReal)⁻¹ :=
    fun y => by rw [probOutput_uniformSample, card_bitVec_any 256]
  simp_rw [hu256]
  cases hz : decodeValidWots l z with
  | none =>
    trans (∑' y : BitVec 256, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * if y = z then 1 else 0)
    · apply tsum_congr; intro y; congr 1
      cases hy : decodeValidWots l y with
      | none =>
        dsimp only
        rw [probOutput_bind_eq_tsum]
        by_cases hyz : y = z
        · subst hyz
          simp only [probOutput_pure, ↓reduceIte, mul_one,
            tsum_probOutput_of_probFailure_zero (sampleValidWots l) (probFailure_sampleValidWots l)]
        · rw [if_neg hyz]
          exact ENNReal.tsum_eq_zero.mpr fun v => by rw [probOutput_pure, if_neg (Ne.symm hyz), mul_zero]
      | some v0 =>
        dsimp only
        have hne : ∀ v : ValidWots l, z ≠ reencodeWots l y v := fun v heq => by
          have := decodeValidWots_reencodeWots l y v v0 hy
          rw [← heq, hz] at this
          cases this
        have hyz : y ≠ z := fun heq => by rw [heq, hz] at hy; cases hy
        rw [if_neg hyz, probOutput_bind_eq_tsum]
        exact ENNReal.tsum_eq_zero.mpr fun v => by rw [probOutput_pure, if_neg (hne v), mul_zero]
    rw [tsum_eq_single z (fun y hy => by simp [hy])]
    simp
  | some vZ =>
    have hloZ : z.extractLsb' 0 128 = encodeWots l vZ.1 :=
      ((decodeWots_some_iff l z vZ.1).mp ((decodeValidWots_eq_some_iff l z vZ).mp hz)).1
    trans (∑' y : BitVec 256, ((2 ^ 256 : Nat) : ENNReal)⁻¹ *
      if (decodeValidWots l y).isSome ∧ y.extractLsb' 128 128 = z.extractLsb' 128 128 then
        Pr[= vZ | sampleValidWots l]
      else 0)
    · apply tsum_congr; intro y; congr 1
      cases hy : decodeValidWots l y with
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
          · have hre : reencodeWots l y vZ = z := by
              unfold reencodeWots
              rw [hhi, ← hloZ]
              apply BitVec.eq_of_getLsbD_eq; intro i hi'
              simp only [combinePrfAns, BitVec.getLsbD_append]
              by_cases h128 : i < 128
              · simp [h128]
              · simp [h128, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
            simp [hre]
          · intro v hne
            have hnez : z ≠ reencodeWots l y v := fun heq => by
              have hlo := congrArg (fun a => a.extractLsb' 0 128) heq
              unfold reencodeWots at hlo
              rw [hloZ, extractLo_combinePrfAns] at hlo
              exact hne (Subtype.ext (encodeWots_inj l vZ.2 v.2 hlo).symm)
            rw [probOutput_pure, if_neg hnez, mul_zero]
        · rw [if_neg (fun h => hhi h.2)]
          refine ENNReal.tsum_eq_zero.mpr fun v => ?_
          have hnez : z ≠ reencodeWots l y v := fun heq => by
            have := congrArg (fun a => a.extractLsb' 128 128) heq
            unfold reencodeWots at this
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
              if (decodeValidWots l (combinePrfAns lo (z.extractLsb' 128 128))).isSome ∧
                 (combinePrfAns lo (z.extractLsb' 128 128)).extractLsb' 128 128 = z.extractLsb' 128 128
              then Pr[= vZ | sampleValidWots l] else 0) =
          ∑' v : ValidWots l, ((2 ^ 256 : Nat) : ENNReal)⁻¹ * Pr[= v | sampleValidWots l] := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun v => encodeWots l v.1.1) ?_ ?_ ?_
        · intro v1 v2 heq
          exact Subtype.ext (Subtype.ext (encodeWots_inj l v1.1.2 v2.1.2 heq))
        · intro lo hlo
          have hcond : (decodeValidWots l (combinePrfAns lo (z.extractLsb' 128 128))).isSome := by
            by_contra hnot
            apply hlo
            simp [hnot]
          cases hd : decodeValidWots l (combinePrfAns lo (z.extractLsb' 128 128)) with
          | none => rw [hd] at hcond; cases hcond
          | some v =>
            have hdec := (decodeWots_some_iff l _ v.1).mp ((decodeValidWots_eq_some_iff l _ v).mp hd)
            rw [extractLo_combinePrfAns] at hdec
            refine ⟨⟨v, ?_⟩, hdec.1.symm⟩
            simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
            refine ⟨ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _), ?_⟩
            rw [probOutput_sampleValidWots l v]
            exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (N_HT l))
        · intro v
          have hdec : decodeValidWots l (combinePrfAns (encodeWots l v.1.1) (z.extractLsb' 128 128)) = some v.1 := by
            rw [decodeValidWots_eq_some_iff, decodeWots_some_iff]
            exact ⟨extractLo_combinePrfAns _ _, v.1.2⟩
          simp only [hdec, Option.isSome_some, extractHi_combinePrfAns, and_self, ↓reduceIte]
          rw [probOutput_sampleValidWots l vZ, probOutput_sampleValidWots l v.1]
      change (∑' lo : BitVec 128,
            ((2 ^ 256 : Nat) : ENNReal)⁻¹ *
              if (decodeValidWots l (combinePrfAns lo (z.extractLsb' 128 128))).isSome ∧
                 (combinePrfAns lo (z.extractLsb' 128 128)).extractLsb' 128 128 = z.extractLsb' 128 128
              then Pr[= vZ | sampleValidWots l] else 0) = _
      rw [hsumLo, ENNReal.tsum_mul_left,
        tsum_probOutput_of_probFailure_zero (sampleValidWots l) (probFailure_sampleValidWots l), mul_one]
    · intro hi hne
      refine ENNReal.tsum_eq_zero.mpr fun lo => by simp [split128, hne]

/-- Patch the `htSearchCap mWots w.l.val`-prefix inside `Fin mWots → BitVec 256`. -/
def patchWotsPrefix (w : WotsLeaf) (mWots : Nat) (raw : Fin mWots → BitVec 256)
    (tgt : ValidWots w.l.val) : Fin mWots → BitVec 256 :=
  vecPatch (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw
    (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) tgt)

theorem patchWotsPrefix_law (w : WotsLeaf) (mWots : Nat) :
    𝒮[sampleVec mWots >>= fun raw => sampleValidWots w.l.val >>= fun v =>
      pure (patchWotsPrefix w mWots raw v)] =
    𝒮[sampleVec mWots] := by
  let k := htSearchCap mWots w.l.val
  have hk : k ≤ mWots := htSearchCap_le mWots w.l.val
  rw [← evalSPMF_bind_left (sampleVec_split_merge k mWots hk)]
  simp only [bind_assoc, pure_bind]
  have hswap : ∀ (a : Fin k → BitVec 256),
      𝒮[sampleVec (mWots - k) >>= fun b => sampleValidWots w.l.val >>= fun v =>
        pure (patchWotsPrefix w mWots (vecMerge k hk a b) v)] =
      𝒮[sampleValidWots w.l.val >>= fun v => sampleVec (mWots - k) >>= fun b =>
        pure (vecMerge k hk (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v) b)] := by
    intro a
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr' _; intro v
    apply evalSPMF_bind_congr' _; intro b
    simp only [patchWotsPrefix, k, vecPrefix_vecMerge, vecPatch_vecMerge]
  have hStep :
      𝒮[sampleVec k >>= fun a => sampleVec (mWots - k) >>= fun b =>
          sampleValidWots w.l.val >>= fun v =>
            pure (patchWotsPrefix w mWots (vecMerge k hk a b) v)] =
      𝒮[sampleVec k >>= fun a => sampleValidWots w.l.val >>= fun v =>
          sampleVec (mWots - k) >>= fun b =>
            pure (vecMerge k hk (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v) b)] := by
    apply evalSPMF_bind_congr' _; intro a; exact hswap a
  rw [hStep]
  have hOuter :
      𝒮[sampleVec k >>= fun a => sampleValidWots w.l.val >>= fun v =>
        sampleVec (mWots - k) >>= fun b =>
          pure (vecMerge k hk (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v) b)] =
      𝒮[(sampleVec k >>= fun a => sampleValidWots w.l.val >>= fun v =>
          pure (patchAt (decodeValidWots w.l.val) (reencodeWots w.l.val) k a v)) >>= fun p =>
        sampleVec (mWots - k) >>= fun b => pure (vecMerge k hk p b)] := by
    simp only [bind_assoc, pure_bind]
  rw [hOuter, evalSPMF_bind_left (patchWots_law w.l.val k), sampleVec_split_merge k mWots hk]

/-! #### 4c. Finite Domain Extraction, `FullSecrets`, `fullOverlay_law`, and `signFromSecrets` -/

private theorem M_FTS_lt_pow32 : M_FTS < 2 ^ 32 := by decide

attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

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

/-- Finite WOTS leaf set extracted from a query footprint `D`. -/
noncomputable def domWots (D : Finset Query) : Finset WotsLeaf := by
  classical
  exact D.biUnion fun q => match wotsFrame q with | some (w, _, _) => {w} | none => ∅

/-- Finite message set extracted from a query footprint `D`. -/
noncomputable def domMsg (D : Finset Query) : Finset Message := by
  classical
  exact D.biUnion fun q =>
    (if queryTag q = TAG_PRF_MSG then {extractMsg36 q} else ∅) ∪
    (match hMsgFrame q with | some (_, _, msg) => {msg} | none => ∅)

/-- Finite downward-closed site set extracted from a query footprint `D`. -/
noncomputable def domSite (D : Finset Query) : Finset Site := by
  classical
  let s0 : Finset Site :=
    insert topRootSite
      ((D.biUnion fun q => match frame q with | some (s, _) => {s} | none => ∅) ∪
       (domWots D).image honestMsgSite)
  exact s0.biUnion siteAncestors

/-- Finite seed set extracted from a query footprint `D` and `domSite D`. -/
noncomputable def domSeed (D : Finset Query) : Finset Seed := by
  classical
  exact (D.biUnion fun q => (prfSeedsOfQuery q).toFinset) ∪
    ((domSite D).biUnion fun s => ((parents s).filterMap Sum.getLeft?).toFinset)

theorem mem_domWots_of_wotsFrame {D : Finset Query} {q : Query} {w : WotsLeaf} {c : Nat} {nd : Node}
    (hq : q ∈ D) (hf : wotsFrame q = some (w, c, nd)) : w ∈ domWots D := by
  classical
  unfold domWots
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, by simp [hf]⟩

theorem mem_domMsg_of_prfMsgFrame {D : Finset Query} {skPrf : BitVec 128} {q : Query} {msg : Message}
    (hq : q ∈ D) (hf : prfMsgFrame skPrf q = some msg) : msg ∈ domMsg D := by
  classical
  unfold domMsg
  rw [Finset.mem_biUnion]
  have htag := (queryTag_of_prfMsgFrame hf).1
  have hqeq := wirePrfMsg_of_prfMsgFrame hf
  have hex : extractMsg36 q = msg := by rw [hqeq]; exact extractMsg36_wirePrfMsg skPrf msg
  exact ⟨q, hq, Finset.mem_union_left _ (by simp [htag, hex])⟩

theorem mem_domMsg_of_hMsgFrame {D : Finset Query} {q : Query} {c : Nat} {r : BitVec 128} {msg : Message}
    (hq : q ∈ D) (hf : hMsgFrame q = some (c, r, msg)) : msg ∈ domMsg D := by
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

theorem mem_domSite_honestMsgSite {D : Finset Query} {w : WotsLeaf} (hw : w ∈ domWots D) :
    honestMsgSite w ∈ domSite D := by
  classical
  unfold domSite
  rw [Finset.mem_biUnion]
  refine ⟨honestMsgSite w, Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_), mem_siteAncestors_self _⟩
  exact Finset.mem_image_of_mem _ hw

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

theorem mem_domSeed_of_prfFrame {D : Finset Query} {skSeed : BitVec 128} {q : Query}
    {s0 : Seed} {os1 : Option Seed} (hq : q ∈ D) (hf : prfFrame skSeed q = some (s0, os1)) :
    s0 ∈ domSeed D ∧ ∀ s1, os1 = some s1 → s1 ∈ domSeed D := by
  classical
  obtain ⟨h0, h1⟩ := prfSeedsOfQuery_mem_of_prfFrame hf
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

/-- All eagerly planted secret values for a run of `Bgs4-S1` (parameterized by symbolic search limits
    `mFts`, `mWots` so Lean's kernel never unfolds `M_FTS` or `M_WOTS`). -/
structure FullSecrets (mFts mWots : Nat) where
  sk : SecretKey
  v : CircuitVals
  rLo : Message → BitVec 128
  rHi : Message → BitVec 128
  ftsRaw : Message → Fin mFts → BitVec 256
  wotsRaw : WotsLeaf → Fin mWots → BitVec 256

/-- Sample all eager secret tables on the finite domain lists of `D` for a fixed `sk`. -/
noncomputable def sampleFullSecretsForSk (mFts mWots : Nat) (D : Finset Query) (sk : SecretKey) :
    ProbComp (FullSecrets mFts mWots) := do
  let sv ← sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let nv ← sampleFn (listSite D) 0 ($ᵗ Node : ProbComp Node)
  let nh ← sampleFn (listSite D) 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127))
  let rLo ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let rHi ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let ftsRaw ← sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts)
  let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
  return { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }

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

/-- Full 5-tag overlay of `ω : FullSecrets mFts mWots` on top of an arbitrary base hash function `base`. -/
noncomputable def fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (q : Query) : BitVec 256 := by
  classical
  exact
    match prfMsgFrame (skPrfOf ω.sk) q with
    | some msg => combinePrfAns (ω.rLo msg) (ω.rHi msg)
    | none =>
      match hMsgFrame q with
      | some (c, r, msg) =>
          if h : r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c then
            ω.ftsRaw msg ⟨c, h.2.1⟩
          else base q
      | none =>
        match wotsFrame q with
        | some (w, c, nd) =>
            if h : nd = ω.v.nv (honestMsgSite w) ∧
                inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val)
                  (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
              ω.wotsRaw w ⟨c, lt_of_lt_of_le h.2.1 (htSearchCap_le mWots w.l.val)⟩
            else base q
        | none =>
          circuitOverlay base (skSeedOf ω.sk) ω.v q

theorem fullOverlay_of_queryTag_lt_two {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} (ht : queryTag q < 2) :
    fullOverlay base ω q = circuitOverlay base (skSeedOf ω.sk) ω.v q := by
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases h : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some m => have := (queryTag_of_prfMsgFrame h).1; simp [TAG_PRF_MSG] at this; omega
  have h3 : hMsgFrame q = none := by
    cases h : hMsgFrame q with
    | none => rfl
    | some r => have := queryTag_of_hMsgFrame h; simp [TAG_H_MSG] at this; omega
  have h4 : wotsFrame q = none := by
    cases h : wotsFrame q with
    | none => rfl
    | some r => have := queryTag_of_wotsFrame h; simp [TAG_H_WOTS] at this; omega
  unfold fullOverlay; rw [h2, h3, h4]

theorem fullOverlay_agrees {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) :
    AgreesOnCircuit (fullOverlay base ω) (skSeedOf ω.sk) ω.v := by
  have hag := circuitOverlay_agrees base (skSeedOf ω.sk) ω.v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pos layer owner pair
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [queryTag_wireBgsPrf]; decide)]
    exact hag.prfBgsLo pos layer owner pair
  · intro pos layer owner pair
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [queryTag_wireBgsPrf]; decide)]
    exact hag.prfBgsHi pos layer owner pair
  · intro l tree leaf pair
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [queryTag_wirePrfHt]; decide)]
    exact hag.prfHtLo l tree leaf pair
  · intro l tree leaf pair h1
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [queryTag_wirePrfHt]; decide)]
    exact hag.prfHtHi l tree leaf pair h1
  · intro s
    have htag : queryTag (canonicalQuery ω.v s) = TAG_CIRCUIT :=
      queryTag_eq_zero_of_frame (frame_siteQuery s _ (List.length_map _))
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [htag]; decide)]
    exact hag.site s

theorem fullOverlay_of_prfMsgFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {msg : Message} (h : prfMsgFrame (skPrfOf ω.sk) q = some msg) :
    fullOverlay base ω q = combinePrfAns (ω.rLo msg) (ω.rHi msg) := by
  unfold fullOverlay; rw [h]

theorem fullOverlay_of_hMsgFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {c : Nat} {r : BitVec 128} {msg : Message} (h : hMsgFrame q = some (c, r, msg)) :
    fullOverlay base ω q =
      letI := Classical.propDecidable
      if hc : r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c then
        ω.ftsRaw msg ⟨c, hc.2.1⟩
      else base q := by
  have htag : queryTag q = TAG_H_MSG := queryTag_of_hMsgFrame h
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases hp : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some m => have := (queryTag_of_prfMsgFrame hp).1; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF_MSG] at this
  unfold fullOverlay; rw [h2, h]; dsimp only
  by_cases hc : r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c
  · rw [dif_pos hc, dif_pos hc]
  · rw [dif_neg hc, dif_neg hc]

theorem fullOverlay_of_wotsFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {w : WotsLeaf} {c : Nat} {nd : Node} (h : wotsFrame q = some (w, c, nd)) :
    fullOverlay base ω q =
      letI := Classical.propDecidable
      if hc : nd = ω.v.nv (honestMsgSite w) ∧
          inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val)
            (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
        ω.wotsRaw w ⟨c, lt_of_lt_of_le hc.2.1 (htSearchCap_le mWots w.l.val)⟩
      else base q := by
  have htag : queryTag q = TAG_H_WOTS := queryTag_of_wotsFrame h
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases hp : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some m => have := (queryTag_of_prfMsgFrame hp).1; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF_MSG] at this
  have h3 : hMsgFrame q = none := by
    cases hm : hMsgFrame q with
    | none => rfl
    | some r => have := queryTag_of_hMsgFrame hm; rw [htag] at this; simp [TAG_H_WOTS, TAG_H_MSG] at this
  unfold fullOverlay; rw [h2, h3, h]; dsimp only
  by_cases hc : nd = ω.v.nv (honestMsgSite w) ∧
      inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val)
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c
  · rw [dif_pos hc, dif_pos hc]
  · rw [dif_neg hc, dif_neg hc]

theorem fullOverlay_wirePrfMsg {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) :
    fullOverlay base ω (wirePrfMsg (skPrfOf ω.sk) msg) = combinePrfAns (ω.rLo msg) (ω.rHi msg) :=
  fullOverlay_of_prfMsgFrame base ω (prfMsgFrame_wirePrfMsg (skPrfOf ω.sk) msg)

theorem fullOverlay_wireHMsg {mFts mWots : Nat} (hmFts : mFts < 2 ^ 32)
    (base : Hash) (ω : FullSecrets mFts mWots) (msg : Message) (c : Fin mFts)
    (hc : inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c.val) :
    fullOverlay base ω (wireHMsg c.val (ω.rLo msg) msg) = ω.ftsRaw msg c := by
  have hc32 : c.val < 2 ^ 32 := lt_trans c.isLt hmFts
  have hf : hMsgFrame (wireHMsg c.val (ω.rLo msg) msg) = some (c.val, ω.rLo msg, msg) := by
    rw [hMsgFrame_wireHMsg, Nat.mod_eq_of_lt hc32]
  rw [fullOverlay_of_hMsgFrame base ω hf, dif_pos ⟨rfl, hc⟩]

theorem fullOverlay_wireHWots {mFts mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (base : Hash) (ω : FullSecrets mFts mWots) (w : WotsLeaf)
    (c : Fin (htSearchCap mWots w.l.val))
    (hc : inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c.val) :
    fullOverlay base ω (wireHWots w.l.val w.tree.val w.leaf.val c.val (ω.v.nv (honestMsgSite w))) =
      ω.wotsRaw w ⟨c.val, lt_of_lt_of_le c.isLt (htSearchCap_le mWots w.l.val)⟩ := by
  have hc24 : c.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le c.isLt (htSearchCap_le mWots w.l.val)) hmWots
  have hf : wotsFrame (wireHWots w.l.val w.tree.val w.leaf.val c.val (ω.v.nv (honestMsgSite w))) =
      some (w, c.val, ω.v.nv (honestMsgSite w)) := by
    rw [wotsFrame_wireHWots w, Nat.mod_eq_of_lt hc24]
  rw [fullOverlay_of_wotsFrame base ω hf, dif_pos ⟨rfl, hc⟩]

/-! #### 4c (cont.). Five-Layer Peeling Proof of `fullOverlay_law` -/

private def layer1 (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (g : D → BitVec 256) : D → BitVec 256 :=
  match Q1 with
  | [] => g
  | q :: rest =>
      let g1 := layer1 D skSeed sv rest g
      if hq : q ∈ D then
        match prfFrame skSeed q with
        | some (s0, some s1) => Function.update g1 ⟨q, hq⟩ (combinePrfAns (sv s0) (sv s1))
        | some (s0, none) => Function.update g1 ⟨q, hq⟩ (combinePrfAns (sv s0) ((g1 ⟨q, hq⟩).extractLsb' 128 128))
        | none => g1
      else g1

private def layer0 (D : Finset Query) (sv : Seed → BitVec 128) (nv : Site → Node)
    (nh : Site → BitVec 127) (L : List Site) (g : D → BitVec 256) : D → BitVec 256 :=
  match L with
  | [] => g
  | s :: rest =>
      let g0 := layer0 D sv nv nh rest g
      let cq := canonicalQuery ⟨sv, nv, nh⟩ s
      if hq : cq ∈ D then Function.update g0 ⟨cq, hq⟩ (combineSiteAns (nv s) (nh s)) else g0

private def layer2 (D : Finset Query) (skPrf : BitVec 128)
    (rLo rHi : Message → BitVec 128) (L : List Message) (g : D → BitVec 256) : D → BitVec 256 :=
  match L with
  | [] => g
  | msg :: rest =>
      let g2 := layer2 D skPrf rLo rHi rest g
      let q := wirePrfMsg skPrf msg
      if hq : q ∈ D then Function.update g2 ⟨q, hq⟩ (combinePrfAns (rLo msg) (rHi msg)) else g2

private def layer3 (mFts : Nat) (D : Finset Query) (rLo : Message → BitVec 128)
    (ftsRaw : Message → Fin mFts → BitVec 256) (L : List Message) (g : D → BitVec 256) :
    D → BitVec 256 :=
  match L with
  | [] => g
  | msg :: rest =>
      overlaySearchAux decodeHMsg (fun c => wireHMsg c (rLo msg) msg) D mFts 0 (ftsRaw msg)
        (layer3 mFts D rLo ftsRaw rest g)

private def layer4 (mWots : Nat) (D : Finset Query) (nv : Site → Node)
    (wotsRaw : WotsLeaf → Fin mWots → BitVec 256) (L : List WotsLeaf) (g : D → BitVec 256) :
    D → BitVec 256 :=
  match L with
  | [] => g
  | w :: rest =>
      overlaySearchAux (decodeWots w.l.val)
        (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (nv (honestMsgSite w)))
        D (htSearchCap mWots w.l.val) 0
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (wotsRaw w))
        (layer4 mWots D nv wotsRaw rest g)

private theorem wireHMsg_inj_on_fuel {mFts : Nat} (hmFts : mFts < 2 ^ 32)
    (r : BitVec 128) (msg : Message)
    (i j : Fin mFts) (heq : wireHMsg (0 + i.val) r msg = wireHMsg (0 + j.val) r msg) : i = j := by
  simp only [Nat.zero_add] at heq
  have hi : i.val < 2 ^ 32 := lt_trans i.isLt hmFts
  have hj : j.val < 2 ^ 32 := lt_trans j.isLt hmFts
  exact Fin.ext (wireHMsg_inj hi hj heq).1

private theorem wireHWots_inj_on_fuel {mWots k : Nat} (hmWots : mWots ≤ 2 ^ 24) (hk : k ≤ mWots)
    (w : WotsLeaf) (nd : Node)
    (i j : Fin k)
    (heq : wireHWots w.l.val w.tree.val w.leaf.val (0 + i.val) nd =
           wireHWots w.l.val w.tree.val w.leaf.val (0 + j.val) nd) : i = j := by
  simp only [Nat.zero_add] at heq
  have hi : i.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le i.isLt hk) hmWots
  have hj : j.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le j.isLt hk) hmWots
  have htr : w.tree.val < 2 ^ 64 :=
    lt_of_lt_of_le w.tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 w.l.val) (by decide)))
  have hlf : w.leaf.val < 4096 :=
    lt_of_lt_of_le w.leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten w.l.val)) (by decide))
  have hl : w.l.val < 16 := lt_trans w.l.isLt (by decide)
  exact Fin.ext (wireHWots_inj hl hl htr htr hlf hlf hi hj heq).2.2.2.1

private theorem layer4_apply_eq {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (nv : Site → Node)
    (wotsRaw : WotsLeaf → Fin mWots → BitVec 256) (L : List WotsLeaf) (g : D → BitVec 256) (q : D) :
    layer4 mWots D nv wotsRaw L g q =
      match wotsFrame q.val with
      | some (w, c, nd) =>
          letI := Classical.propDecidable
          if h : w ∈ L ∧ nd = nv (honestMsgSite w) ∧
              inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val)
                (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (wotsRaw w)) c then
            wotsRaw w ⟨c, lt_of_lt_of_le h.2.2.1 (htSearchCap_le mWots w.l.val)⟩
          else g q
      | none => g q := by
  classical
  induction L with
  | nil =>
    unfold layer4
    cases wotsFrame q.val <;> simp
  | cons w rest ih =>
    unfold layer4
    let kw := htSearchCap mWots w.l.val
    have hkw : kw ≤ mWots := htSearchCap_le mWots w.l.val
    rw [overlaySearchAux_apply_eq (decodeWots w.l.val) _ D kw 0
      (vecPrefix kw hkw (wotsRaw w)) _ (wireHWots_inj_on_fuel hmWots hkw w _) q]
    cases hw : wotsFrame q.val with
    | none =>
      have hnot : ¬ ∃ c : Fin kw, inSearchPrefix (decodeWots w.l.val) kw (vecPrefix kw hkw (wotsRaw w)) c.val ∧
          q.val = wireHWots w.l.val w.tree.val w.leaf.val (0 + c.val) (nv (honestMsgSite w)) := by
        rintro ⟨c, _, heq⟩
        simp only [Nat.zero_add] at heq
        rw [heq, wotsFrame_wireHWots w] at hw
        cases hw
      rw [dif_neg hnot, ih, hw]
    | some p =>
      rcases p with ⟨w', c', nd'⟩
      dsimp only
      by_cases hhit : w' = w ∧ nd' = nv (honestMsgSite w) ∧
          inSearchPrefix (decodeWots w.l.val) kw (vecPrefix kw hkw (wotsRaw w)) c'
      · rcases hhit with ⟨rfl, rfl, hcPref⟩
        have hqEq : q.val = wireHWots w'.l.val w'.tree.val w'.leaf.val c' (nv (honestMsgSite w')) :=
          (wireHWots_of_wotsFrame hw).1
        have hex : ∃ c : Fin kw, inSearchPrefix (decodeWots w'.l.val) kw (vecPrefix kw hkw (wotsRaw w')) c.val ∧
            q.val = wireHWots w'.l.val w'.tree.val w'.leaf.val (0 + c.val) (nv (honestMsgSite w')) :=
          ⟨⟨c', hcPref.1⟩, hcPref, by simpa using hqEq⟩
        rw [dif_pos hex, dif_pos ⟨List.mem_cons_self, rfl, hcPref⟩]
        have hch : Classical.choose hex = ⟨c', hcPref.1⟩ :=
          wireHWots_inj_on_fuel hmWots hkw w' _ _ _ ((Classical.choose_spec hex).2.symm.trans (by simpa using hqEq))
        rw [hch]; rfl
      · have hnot : ¬ ∃ c : Fin kw, inSearchPrefix (decodeWots w.l.val) kw (vecPrefix kw hkw (wotsRaw w)) c.val ∧
            q.val = wireHWots w.l.val w.tree.val w.leaf.val (0 + c.val) (nv (honestMsgSite w)) := by
          rintro ⟨c, hcPref, heq⟩
          simp only [Nat.zero_add] at heq
          have hc24 : c.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le c.isLt hkw) hmWots
          rw [heq, wotsFrame_wireHWots w, Nat.mod_eq_of_lt hc24] at hw
          injection hw with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
          rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
          exact hhit ⟨rfl, rfl, hcPref⟩
        rw [dif_neg hnot, ih, hw]; dsimp only
        by_cases hrest : w' ∈ rest ∧ nd' = nv (honestMsgSite w') ∧
            inSearchPrefix (decodeWots w'.l.val) (htSearchCap mWots w'.l.val)
              (vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val) (wotsRaw w')) c'
        · rw [dif_pos hrest, dif_pos ⟨List.mem_cons_of_mem w hrest.1, hrest.2⟩]
        · have hnot' : ¬ (w' ∈ w :: rest ∧ nd' = nv (honestMsgSite w') ∧
              inSearchPrefix (decodeWots w'.l.val) (htSearchCap mWots w'.l.val)
                (vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val) (wotsRaw w')) c') := by
            rintro ⟨hwm, hnd, hcp⟩
            rcases List.mem_cons.mp hwm with rfl | hwr
            · exact hhit ⟨rfl, hnd, hcp⟩
            · exact hrest ⟨hwr, hnd, hcp⟩
          rw [dif_neg hrest, dif_neg hnot']

private theorem layer3_apply_eq {mFts : Nat} (hmFts : mFts < 2 ^ 32)
    (D : Finset Query) (rLo : Message → BitVec 128)
    (ftsRaw : Message → Fin mFts → BitVec 256) (L : List Message) (g : D → BitVec 256) (q : D) :
    layer3 mFts D rLo ftsRaw L g q =
      match hMsgFrame q.val with
      | some (c, r, msg) =>
          letI := Classical.propDecidable
          if h : msg ∈ L ∧ r = rLo msg ∧ inSearchPrefix decodeHMsg mFts (ftsRaw msg) c then
            ftsRaw msg ⟨c, h.2.2.1⟩
          else g q
      | none => g q := by
  classical
  induction L with
  | nil =>
    unfold layer3
    cases hMsgFrame q.val <;> simp
  | cons msg rest ih =>
    unfold layer3
    rw [overlaySearchAux_apply_eq decodeHMsg _ D mFts 0 (ftsRaw msg) _ (wireHMsg_inj_on_fuel hmFts _ _) q]
    cases hm : hMsgFrame q.val with
    | none =>
      have hnot : ¬ ∃ c : Fin mFts, inSearchPrefix decodeHMsg mFts (ftsRaw msg) c.val ∧
          q.val = wireHMsg (0 + c.val) (rLo msg) msg := by
        rintro ⟨c, _, heq⟩
        simp only [Nat.zero_add] at heq
        rw [heq, hMsgFrame_wireHMsg] at hm
        cases hm
      rw [dif_neg hnot, ih, hm]
    | some p =>
      rcases p with ⟨c', r', msg'⟩
      dsimp only
      by_cases hhit : msg' = msg ∧ r' = rLo msg ∧ inSearchPrefix decodeHMsg mFts (ftsRaw msg) c'
      · rcases hhit with ⟨rfl, rfl, hcPref⟩
        have hqEq : q.val = wireHMsg c' (rLo msg') msg' := (wireHMsg_of_hMsgFrame hm).1
        have hex : ∃ c : Fin mFts, inSearchPrefix decodeHMsg mFts (ftsRaw msg') c.val ∧
            q.val = wireHMsg (0 + c.val) (rLo msg') msg' :=
          ⟨⟨c', hcPref.1⟩, hcPref, by simpa using hqEq⟩
        rw [dif_pos hex, dif_pos ⟨List.mem_cons_self, rfl, hcPref⟩]
        have hch : Classical.choose hex = ⟨c', hcPref.1⟩ :=
          wireHMsg_inj_on_fuel hmFts _ _ _ _ ((Classical.choose_spec hex).2.symm.trans (by simpa using hqEq))
        rw [hch]
      · have hnot : ¬ ∃ c : Fin mFts, inSearchPrefix decodeHMsg mFts (ftsRaw msg) c.val ∧
            q.val = wireHMsg (0 + c.val) (rLo msg) msg := by
          rintro ⟨c, hcPref, heq⟩
          simp only [Nat.zero_add] at heq
          have hc32 : c.val < 2 ^ 32 := lt_trans c.isLt hmFts
          rw [heq, hMsgFrame_wireHMsg, Nat.mod_eq_of_lt hc32] at hm
          injection hm with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
          rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
          exact hhit ⟨rfl, rfl, hcPref⟩
        rw [dif_neg hnot, ih, hm]; dsimp only
        by_cases hrest : msg' ∈ rest ∧ r' = rLo msg' ∧ inSearchPrefix decodeHMsg mFts (ftsRaw msg') c'
        · rw [dif_pos hrest, dif_pos ⟨List.mem_cons_of_mem msg hrest.1, hrest.2⟩]
        · have hnot' : ¬ (msg' ∈ msg :: rest ∧ r' = rLo msg' ∧ inSearchPrefix decodeHMsg mFts (ftsRaw msg') c') := by
            rintro ⟨hmm, hr, hcp⟩
            rcases List.mem_cons.mp hmm with rfl | hmr
            · exact hhit ⟨rfl, hr, hcp⟩
            · exact hrest ⟨hmr, hr, hcp⟩
          rw [dif_neg hrest, dif_neg hnot']

private theorem layer2_apply_eq (D : Finset Query) (skPrf : BitVec 128)
    (rLo rHi : Message → BitVec 128) (L : List Message) (g : D → BitVec 256) (q : D) :
    layer2 D skPrf rLo rHi L g q =
      match prfMsgFrame skPrf q.val with
      | some msg => if msg ∈ L then combinePrfAns (rLo msg) (rHi msg) else g q
      | none => g q := by
  induction L with
  | nil =>
    unfold layer2
    cases prfMsgFrame skPrf q.val <;> simp
  | cons msg rest ih =>
    unfold layer2; dsimp only
    by_cases hq : q.val = wirePrfMsg skPrf msg
    · have hmem : wirePrfMsg skPrf msg ∈ D := hq ▸ q.property
      have hqSub : q = ⟨wirePrfMsg skPrf msg, hmem⟩ := Subtype.ext hq
      have h1 : prfMsgFrame skPrf q.val = some msg := by rw [hq, prfMsgFrame_wirePrfMsg]
      rw [dif_pos hmem, h1]; dsimp only; rw [if_pos List.mem_cons_self, hqSub, Function.update_self]
    · have hupd : (if h : wirePrfMsg skPrf msg ∈ D then
          Function.update (layer2 D skPrf rLo rHi rest g) ⟨wirePrfMsg skPrf msg, h⟩ (combinePrfAns (rLo msg) (rHi msg))
          else layer2 D skPrf rLo rHi rest g) q = layer2 D skPrf rLo rHi rest g q := by
        by_cases hmem : wirePrfMsg skPrf msg ∈ D
        · rw [dif_pos hmem]
          exact Function.update_of_ne (fun he : q = ⟨wirePrfMsg skPrf msg, hmem⟩ => hq (congrArg Subtype.val he)) _ _
        · rw [dif_neg hmem]
      rw [hupd, ih]
      cases hp : prfMsgFrame skPrf q.val with
      | none => rfl
      | some msg' =>
        have hne : msg' ≠ msg := fun heq => by
          subst heq; exact hq (wirePrfMsg_of_prfMsgFrame hp)
        simp [hne]

private theorem layer0_apply_eq (D : Finset Query) (sv : Seed → BitVec 128) (nv : Site → Node)
    (nh : Site → BitVec 127) (L : List Site) (g : D → BitVec 256) (q : D) :
    layer0 D sv nv nh L g q =
      match frame q.val with
      | some (s, xs) =>
          if s ∈ L ∧ xs = (parents s).map (labelNode ⟨sv, nv, nh⟩) then
            combineSiteAns (nv s) (nh s)
          else g q
      | none => g q := by
  induction L with
  | nil =>
    unfold layer0
    cases frame q.val <;> simp
  | cons s rest ih =>
    unfold layer0; dsimp only
    by_cases hq : q.val = canonicalQuery ⟨sv, nv, nh⟩ s
    · have hmem : canonicalQuery ⟨sv, nv, nh⟩ s ∈ D := hq ▸ q.property
      have hqSub : q = ⟨canonicalQuery ⟨sv, nv, nh⟩ s, hmem⟩ := Subtype.ext hq
      have hfr : frame q.val = some (s, (parents s).map (labelNode ⟨sv, nv, nh⟩)) := by
        rw [hq]; exact frame_siteQuery s _ (List.length_map _)
      rw [dif_pos hmem, hfr]; dsimp only; rw [if_pos ⟨List.mem_cons_self, rfl⟩, hqSub, Function.update_self]
    · have hupd : (if h : canonicalQuery ⟨sv, nv, nh⟩ s ∈ D then
          Function.update (layer0 D sv nv nh rest g) ⟨canonicalQuery ⟨sv, nv, nh⟩ s, h⟩ (combineSiteAns (nv s) (nh s))
          else layer0 D sv nv nh rest g) q = layer0 D sv nv nh rest g q := by
        by_cases hmem : canonicalQuery ⟨sv, nv, nh⟩ s ∈ D
        · rw [dif_pos hmem]
          exact Function.update_of_ne (fun he : q = ⟨canonicalQuery ⟨sv, nv, nh⟩ s, hmem⟩ => hq (congrArg Subtype.val he)) _ _
        · rw [dif_neg hmem]
      rw [hupd, ih]
      cases hfr : frame q.val with
      | none => rfl
      | some p =>
        rcases p with ⟨s', xs'⟩
        by_cases heq : s' = s ∧ xs' = (parents s).map (labelNode ⟨sv, nv, nh⟩)
        · rcases heq with ⟨rfl, rfl⟩
          exact absurd (siteQuery_of_frame hfr).1 hq
        · have hiff : (s' ∈ s :: rest ∧ xs' = (parents s').map (labelNode ⟨sv, nv, nh⟩)) ↔
              (s' ∈ rest ∧ xs' = (parents s').map (labelNode ⟨sv, nv, nh⟩)) := by
            constructor
            · rintro ⟨hmem, hxs⟩
              rcases List.mem_cons.mp hmem with rfl | hr
              · exact absurd ⟨rfl, hxs⟩ heq
              · exact ⟨hr, hxs⟩
            · rintro ⟨hr, hxs⟩; exact ⟨List.mem_cons_of_mem s hr, hxs⟩
          simp only [hiff]

private theorem layer1_apply_eq (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) (g : D → BitVec 256) (q : D) :
    layer1 D skSeed sv Q1 g q =
      if q.val ∈ Q1 then
        match prfFrame skSeed q.val with
        | some (s0, some s1) => combinePrfAns (sv s0) (sv s1)
        | some (s0, none) => combinePrfAns (sv s0) ((g q).extractLsb' 128 128)
        | none => g q
      else g q := by
  induction Q1 with
  | nil => simp [layer1]
  | cons q0 rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hq0Not, hndRest⟩
    unfold layer1; dsimp only
    by_cases heq : q.val = q0
    · have hmem : q0 ∈ D := heq ▸ q.property
      have hqSub : q = ⟨q0, hmem⟩ := Subtype.ext heq
      have hrestVal : layer1 D skSeed sv rest g q = g q := by
        rw [ih hndRest, if_neg (by rwa [heq])]
      rw [dif_pos hmem, if_pos (by rw [heq]; exact List.mem_cons_self)]
      cases hp : prfFrame skSeed q0 with
      | none =>
        rw [heq, hp]; exact hrestVal
      | some p =>
        rcases p with ⟨s0, os1⟩
        cases os1 with
        | none =>
          dsimp only
          have hpq : prfFrame skSeed q.val = some (s0, none) := by rw [heq, hp]
          rw [hpq]; dsimp only
          rw [hqSub, Function.update_self]
          have hrv : layer1 D skSeed sv rest g ⟨q0, hmem⟩ = g ⟨q0, hmem⟩ := by rwa [← hqSub]
          rw [hrv]
        | some s1 =>
          dsimp only
          have hpq : prfFrame skSeed q.val = some (s0, some s1) := by rw [heq, hp]
          rw [hpq]; dsimp only
          rw [hqSub, Function.update_self]
    · have hstep : (if hq : q0 ∈ D then
          match prfFrame skSeed q0 with
          | some (s0, some s1) => Function.update (layer1 D skSeed sv rest g) ⟨q0, hq⟩ (combinePrfAns (sv s0) (sv s1))
          | some (s0, none) => Function.update (layer1 D skSeed sv rest g) ⟨q0, hq⟩
              (combinePrfAns (sv s0) ((layer1 D skSeed sv rest g ⟨q0, hq⟩).extractLsb' 128 128))
          | none => layer1 D skSeed sv rest g
          else layer1 D skSeed sv rest g) q = layer1 D skSeed sv rest g q := by
        by_cases hmem : q0 ∈ D
        · rw [dif_pos hmem]
          have hqne : q ≠ ⟨q0, hmem⟩ := fun h => heq (congrArg Subtype.val h)
          cases prfFrame skSeed q0 with
          | none => rfl
          | some p => rcases p with ⟨s0, os1⟩; cases os1 <;> exact Function.update_of_ne hqne _ _
        · rw [dif_neg hmem]
      rw [hstep, ih hndRest]
      simp [heq]

private theorem layer4_of_none {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (nv : Site → Node) (wotsRaw : WotsLeaf → Fin mWots → BitVec 256)
    (L : List WotsLeaf) (g : D → BitVec 256) {q : D} (h : wotsFrame q.val = none) :
    layer4 mWots D nv wotsRaw L g q = g q := by
  rw [layer4_apply_eq hmWots, h]

private theorem layer3_of_none {mFts : Nat} (hmFts : mFts < 2 ^ 32)
    (D : Finset Query) (rLo : Message → BitVec 128) (ftsRaw : Message → Fin mFts → BitVec 256)
    (L : List Message) (g : D → BitVec 256) {q : D} (h : hMsgFrame q.val = none) :
    layer3 mFts D rLo ftsRaw L g q = g q := by
  rw [layer3_apply_eq hmFts, h]

private theorem layer2_of_none (D : Finset Query) (skPrf : BitVec 128)
    (rLo rHi : Message → BitVec 128) (L : List Message) (g : D → BitVec 256)
    {q : D} (h : prfMsgFrame skPrf q.val = none) :
    layer2 D skPrf rLo rHi L g q = g q := by
  rw [layer2_apply_eq, h]

private theorem layer0_of_none (D : Finset Query) (sv : Seed → BitVec 128) (nv : Site → Node)
    (nh : Site → BitVec 127) (L : List Site) (g : D → BitVec 256)
    {q : D} (h : frame q.val = none) :
    layer0 D sv nv nh L g q = g q := by
  rw [layer0_apply_eq, h]

private theorem layer1_of_none (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) (g : D → BitVec 256)
    {q : D} (h : prfFrame skSeed q.val = none) :
    layer1 D skSeed sv Q1 g q = g q := by
  rw [layer1_apply_eq D skSeed sv Q1 hnd, h]
  split_ifs <;> rfl

private theorem fullOverlay_eq_layers {mFts mWots : Nat} (hmFts : mFts < 2 ^ 32)
    (hmWots : mWots ≤ 2 ^ 24) (D : Finset Query) (ω : FullSecrets mFts mWots) (g : D → BitVec 256) :
    (fun q : D => fullOverlay (extend D ∅ g) ω q.val) =
      layer4 mWots D ω.v.nv ω.wotsRaw (listWots D)
        (layer3 mFts D ω.rLo ω.ftsRaw (listMsg D)
          (layer2 D (skPrfOf ω.sk) ω.rLo ω.rHi (listMsg D)
            (layer0 D ω.v.sv ω.v.nv ω.v.nh (listSite D)
              (layer1 D (skSeedOf ω.sk) ω.v.sv
                ((D.filter fun q => (prfFrame (skSeedOf ω.sk) q).isSome).toList) g)))) := by
  classical
  funext q
  set Q1 := (D.filter fun q => (prfFrame (skSeedOf ω.sk) q).isSome).toList
  have hQ1nd : Q1.Nodup := Finset.nodup_toList _
  have hext : extend D ∅ g q.val = g q := by simp [extend, q.property]
  cases h2 : prfMsgFrame (skPrfOf ω.sk) q.val with
  | some msg =>
    have htag : queryTag q.val = TAG_PRF_MSG := (queryTag_of_prfMsgFrame h2).1
    have h4 : wotsFrame q.val = none := by
      cases h : wotsFrame q.val with | none => rfl | some r =>
        have := queryTag_of_wotsFrame h; rw [htag] at this; simp [TAG_PRF_MSG, TAG_H_WOTS] at this
    have h3 : hMsgFrame q.val = none := by
      cases h : hMsgFrame q.val with | none => rfl | some r =>
        have := queryTag_of_hMsgFrame h; rw [htag] at this; simp [TAG_PRF_MSG, TAG_H_MSG] at this
    have hmsg : msg ∈ listMsg D := (mem_listMsg D msg).mpr (mem_domMsg_of_prfMsgFrame q.property h2)
    rw [fullOverlay_of_prfMsgFrame _ ω h2, layer4_of_none hmWots _ _ _ _ _ h4,
        layer3_of_none hmFts _ _ _ _ _ h3, layer2_apply_eq, h2]; dsimp only
    rw [if_pos hmsg]
  | none =>
    cases h3 : hMsgFrame q.val with
    | some p3 =>
      rcases p3 with ⟨c, r, msg⟩
      have htag : queryTag q.val = TAG_H_MSG := queryTag_of_hMsgFrame h3
      have h4 : wotsFrame q.val = none := by
        cases h : wotsFrame q.val with | none => rfl | some rr =>
          have := queryTag_of_wotsFrame h; rw [htag] at this; simp [TAG_H_MSG, TAG_H_WOTS] at this
      have h0 : frame q.val = none := by
        cases h : frame q.val with | none => rfl | some rr =>
          have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_H_MSG, TAG_CIRCUIT] at this
      have h1 : prfFrame (skSeedOf ω.sk) q.val = none := by
        cases h : prfFrame (skSeedOf ω.sk) q.val with | none => rfl | some rr =>
          have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF] at this
      have hmsg : msg ∈ listMsg D := (mem_listMsg D msg).mpr (mem_domMsg_of_hMsgFrame q.property h3)
      rw [fullOverlay_of_hMsgFrame _ ω h3, layer4_of_none hmWots _ _ _ _ _ h4, layer3_apply_eq hmFts, h3]
      dsimp only
      by_cases hc : r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c
      · rw [dif_pos hc, dif_pos ⟨hmsg, hc⟩]
      · rw [dif_neg hc, dif_neg (fun h => hc h.2), hext,
            layer2_of_none _ _ _ _ _ _ h2, layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    | none =>
      cases h4 : wotsFrame q.val with
      | some p4 =>
        rcases p4 with ⟨w, c, nd⟩
        have htag : queryTag q.val = TAG_H_WOTS := queryTag_of_wotsFrame h4
        have h0 : frame q.val = none := by
          cases h : frame q.val with | none => rfl | some rr =>
            have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_CIRCUIT] at this
        have h1 : prfFrame (skSeedOf ω.sk) q.val = none := by
          cases h : prfFrame (skSeedOf ω.sk) q.val with | none => rfl | some rr =>
            have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF] at this
        have hw : w ∈ listWots D := (mem_listWots D w).mpr (mem_domWots_of_wotsFrame q.property h4)
        rw [fullOverlay_of_wotsFrame _ ω h4, layer4_apply_eq hmWots, h4]
        dsimp only
        by_cases hc : nd = ω.v.nv (honestMsgSite w) ∧ inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c
        · rw [dif_pos hc, dif_pos ⟨hw, hc⟩]
        · rw [dif_neg hc, dif_neg (fun h => hc h.2), hext,
              layer3_of_none hmFts _ _ _ _ _ h3, layer2_of_none _ _ _ _ _ _ h2,
              layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
      | none =>
        rw [layer4_of_none hmWots _ _ _ _ _ h4, layer3_of_none hmFts _ _ _ _ _ h3, layer2_of_none _ _ _ _ _ _ h2]
        have hfo : fullOverlay (extend D ∅ g) ω q.val = circuitOverlay (extend D ∅ g) (skSeedOf ω.sk) ω.v q.val := by
          unfold fullOverlay; rw [h2, h3, h4]
        rw [hfo]
        unfold circuitOverlay
        cases h1 : prfFrame (skSeedOf ω.sk) q.val with
        | some p1 =>
          have h0 : frame q.val = none := frame_eq_none_of_prfFrame h1
          have hmemQ1 : q.val ∈ Q1 := by
            simp only [Q1, Finset.mem_toList, Finset.mem_filter, q.property, h1, Option.isSome_some, and_self]
          rw [layer0_of_none _ _ _ _ _ _ h0, layer1_apply_eq D _ _ Q1 hQ1nd, if_pos hmemQ1, h1]
          rcases p1 with ⟨s0, os1⟩
          cases os1 <;> simp [hext]
        | none =>
          rw [layer0_apply_eq]
          cases h0 : frame q.val with
          | none =>
            rw [layer1_of_none _ _ _ Q1 hQ1nd _ h1, hext]
          | some p0 =>
            rcases p0 with ⟨s, xs⟩
            dsimp only
            have hs : s ∈ listSite D := (mem_listSite D s).mpr (mem_domSite_of_frame q.property h0)
            by_cases hxs : xs = (parents s).map (labelNode ω.v)
            · rw [if_pos hxs, if_pos ⟨hs, hxs⟩]
            · rw [if_neg hxs, if_neg (fun h => hxs h.2), layer1_of_none _ _ _ Q1 hQ1nd _ h1, hext]

private theorem peel_layer4 {α : Type} {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (nv : Site → Node)
    (L : List WotsLeaf) (hnd : L.Nodup) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L (fun _ => 0) (sampleVec mWots) >>= fun wotsRaw =>
      tableDraw D >>= fun g => k (layer4 mWots D nv wotsRaw L g)] =
    𝒮[tableDraw D >>= k] := by
  induction L generalizing k with
  | nil => simp [sampleFn, layer4]
  | cons w rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hwNot, hndRest⟩
    simp only [sampleFn, layer4, bind_assoc, pure_bind]
    have hEq : ∀ (raw : Fin mWots → BitVec 256) (f : WotsLeaf → Fin mWots → BitVec 256) (g : D → BitVec 256),
        layer4 mWots D nv (Function.update f w raw) rest g = layer4 mWots D nv f rest g := by
      intro raw f g
      funext q
      rw [layer4_apply_eq hmWots, layer4_apply_eq hmWots]
      cases wotsFrame q.val with
      | none => rfl
      | some p =>
        rcases p with ⟨w', c', nd'⟩
        dsimp only
        by_cases hmem : w' ∈ rest
        · have hne : w' ≠ w := fun h => hwNot (h ▸ hmem)
          have huf : Function.update f w raw w' = f w' := Function.update_of_ne hne raw f
          rw [huf]
        · simp [hmem]
    simp_rw [Function.update_self, hEq]
    rw [evalSPMF_bind_bind_swap]
    have hinner : ∀ f : WotsLeaf → Fin mWots → BitVec 256,
        𝒮[sampleVec mWots >>= fun raw => tableDraw D >>= fun g =>
          k (overlaySearchAux (decodeWots w.l.val)
            (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (nv (honestMsgSite w)))
            D (htSearchCap mWots w.l.val) 0
            (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw)
            (layer4 mWots D nv f rest g))] =
        𝒮[tableDraw D >>= fun g => k (layer4 mWots D nv f rest g)] := by
      intro f
      let kw := htSearchCap mWots w.l.val
      have hkw : kw ≤ mWots := htSearchCap_le mWots w.l.val
      rw [sampleVec_prefix_map kw hkw (fun raw => tableDraw D >>= fun g =>
        k (overlaySearchAux (decodeWots w.l.val)
          (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (nv (honestMsgSite w)))
          D kw 0 raw (layer4 mWots D nv f rest g)))]
      have hcomm : ∀ (raw : Fin kw → BitVec 256) (g : D → BitVec 256),
          overlaySearchAux (decodeWots w.l.val)
            (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (nv (honestMsgSite w)))
            D kw 0 raw (layer4 mWots D nv f rest g) =
          layer4 mWots D nv f rest
            (overlaySearchAux (decodeWots w.l.val)
              (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (nv (honestMsgSite w)))
              D kw 0 raw g) := by
        intro raw g; funext q
        rw [overlaySearchAux_apply_eq (decodeWots w.l.val) _ D kw 0 raw _ (wireHWots_inj_on_fuel hmWots hkw w _) q,
            layer4_apply_eq hmWots, layer4_apply_eq hmWots,
            overlaySearchAux_apply_eq (decodeWots w.l.val) _ D kw 0 raw _ (wireHWots_inj_on_fuel hmWots hkw w _) q]
        cases hw : wotsFrame q.val with
        | none => rfl
        | some p =>
          rcases p with ⟨w', c', nd'⟩
          by_cases hmem : w' ∈ rest
          · have hne : w' ≠ w := fun h => hwNot (h ▸ hmem)
            have hnot : ¬ ∃ c : Fin kw, inSearchPrefix (decodeWots w.l.val) kw raw c.val ∧
                q.val = wireHWots w.l.val w.tree.val w.leaf.val (0 + c.val) (nv (honestMsgSite w)) := by
              rintro ⟨c, _, heq⟩
              simp only [Nat.zero_add] at heq
              rw [heq, wotsFrame_wireHWots w] at hw
              injection hw with hp; exact hne (Prod.mk.inj hp).1.symm
            rw [dif_neg hnot, dif_neg hnot]
          · simp only [hmem, false_and, ↓reduceDIte]
      simp_rw [hcomm]
      exact overlaySearch_law (decodeWots w.l.val) _ D kw 0 (wireHWots_inj_on_fuel hmWots hkw w _) (fun g => k (layer4 mWots D nv f rest g))
    rw [evalSPMF_bind_congr' _ hinner]
    exact ih hndRest k

private theorem peel_layer3 {α : Type} {mFts : Nat} (hmFts : mFts < 2 ^ 32)
    (D : Finset Query) (rLo : Message → BitVec 128)
    (L : List Message) (hnd : L.Nodup) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L (fun _ => 0) (sampleVec mFts) >>= fun ftsRaw =>
      tableDraw D >>= fun g => k (layer3 mFts D rLo ftsRaw L g)] =
    𝒮[tableDraw D >>= k] := by
  induction L generalizing k with
  | nil => simp [sampleFn, layer3]
  | cons msg rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hmsgNot, hndRest⟩
    simp only [sampleFn, layer3, bind_assoc, pure_bind]
    have hEq : ∀ (raw : Fin mFts → BitVec 256) (f : Message → Fin mFts → BitVec 256) (g : D → BitVec 256),
        layer3 mFts D rLo (Function.update f msg raw) rest g = layer3 mFts D rLo f rest g := by
      intro raw f g
      funext q
      rw [layer3_apply_eq hmFts, layer3_apply_eq hmFts]
      cases hMsgFrame q.val with
      | none => rfl
      | some p =>
        rcases p with ⟨c', r', msg'⟩
        dsimp only
        by_cases hmem : msg' ∈ rest
        · have hne : msg' ≠ msg := fun h => hmsgNot (h ▸ hmem)
          have huf : Function.update f msg raw msg' = f msg' := Function.update_of_ne hne raw f
          rw [huf]
        · simp [hmem]
    simp_rw [Function.update_self, hEq]
    rw [evalSPMF_bind_bind_swap]
    have hinner : ∀ f : Message → Fin mFts → BitVec 256,
        𝒮[sampleVec mFts >>= fun raw => tableDraw D >>= fun g =>
          k (overlaySearchAux decodeHMsg (fun c => wireHMsg c (rLo msg) msg) D mFts 0 raw (layer3 mFts D rLo f rest g))] =
        𝒮[tableDraw D >>= fun g => k (layer3 mFts D rLo f rest g)] := by
      intro f
      have hcomm : ∀ (raw : Fin mFts → BitVec 256) (g : D → BitVec 256),
          overlaySearchAux decodeHMsg (fun c => wireHMsg c (rLo msg) msg) D mFts 0 raw (layer3 mFts D rLo f rest g) =
          layer3 mFts D rLo f rest (overlaySearchAux decodeHMsg (fun c => wireHMsg c (rLo msg) msg) D mFts 0 raw g) := by
        intro raw g; funext q
        rw [overlaySearchAux_apply_eq decodeHMsg _ D mFts 0 raw _ (wireHMsg_inj_on_fuel hmFts _ _) q,
            layer3_apply_eq hmFts, layer3_apply_eq hmFts,
            overlaySearchAux_apply_eq decodeHMsg _ D mFts 0 raw _ (wireHMsg_inj_on_fuel hmFts _ _) q]
        cases hm : hMsgFrame q.val with
        | none => rfl
        | some p =>
          rcases p with ⟨c', r', msg'⟩
          by_cases hmem : msg' ∈ rest
          · have hne : msg' ≠ msg := fun h => hmsgNot (h ▸ hmem)
            have hnot : ¬ ∃ c : Fin mFts, inSearchPrefix decodeHMsg mFts raw c.val ∧
                q.val = wireHMsg (0 + c.val) (rLo msg) msg := by
              rintro ⟨c, _, heq⟩
              simp only [Nat.zero_add] at heq
              rw [heq, hMsgFrame_wireHMsg] at hm
              injection hm with hp; exact hne (Prod.mk.inj (Prod.mk.inj hp).2).2.symm
            rw [dif_neg hnot, dif_neg hnot]
          · simp only [hmem, false_and, ↓reduceDIte]
      simp_rw [hcomm]
      exact overlaySearch_law decodeHMsg _ D mFts 0 (wireHMsg_inj_on_fuel hmFts _ _) (fun g => k (layer3 mFts D rLo f rest g))
    rw [evalSPMF_bind_congr' _ hinner]
    exact ih hndRest k

private theorem peel_layer2 {α : Type} (D : Finset Query) (skPrf : BitVec 128)
    (L : List Message) (hnd : L.Nodup) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rLo =>
      sampleFn L 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rHi =>
      tableDraw D >>= fun g => k (layer2 D skPrf rLo rHi L g)] =
    𝒮[tableDraw D >>= k] := by
  induction L generalizing k with
  | nil => simp [sampleFn, layer2]
  | cons msg rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hmsgNot, hndRest⟩
    simp only [sampleFn, layer2, bind_assoc, pure_bind]
    have hEq : ∀ (vLo vHi : BitVec 128) (fLo fHi : Message → BitVec 128) (g : D → BitVec 256),
        layer2 D skPrf (Function.update fLo msg vLo) (Function.update fHi msg vHi) rest g =
        layer2 D skPrf fLo fHi rest g := by
      intro vLo vHi fLo fHi g; funext q
      rw [layer2_apply_eq, layer2_apply_eq]
      cases prfMsgFrame skPrf q.val with
      | none => rfl
      | some msg' =>
        by_cases hmem : msg' ∈ rest
        · have hne : msg' ≠ msg := fun h => hmsgNot (h ▸ hmem)
          simp only [hmem, ↓reduceIte, Function.update_of_ne hne]
        · simp [hmem]
    simp_rw [Function.update_self, hEq]
    -- Reorder draws: fLo, fHi outer; vLo, vHi inner next to g
    trans 𝒮[sampleFn rest 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun fLo =>
        sampleFn rest 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun fHi =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vLo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vHi =>
        tableDraw D >>= fun g =>
        k (if hq : wirePrfMsg skPrf msg ∈ D then
            Function.update (layer2 D skPrf fLo fHi rest g) ⟨wirePrfMsg skPrf msg, hq⟩ (combinePrfAns vLo vHi)
          else layer2 D skPrf fLo fHi rest g)]
    · rw [evalSPMF_bind_bind_swap]
      apply evalSPMF_bind_congr' _; intro fLo
      trans 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vLo =>
          sampleFn rest 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun fHi =>
          ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vHi =>
          tableDraw D >>= fun g =>
          k (if hq : wirePrfMsg skPrf msg ∈ D then
              Function.update (layer2 D skPrf fLo fHi rest g) ⟨wirePrfMsg skPrf msg, hq⟩ (combinePrfAns vLo vHi)
            else layer2 D skPrf fLo fHi rest g)]
      · apply evalSPMF_bind_congr' _; intro vLo
        exact evalSPMF_bind_bind_swap _ _ _
      · exact evalSPMF_bind_bind_swap _ _ _
    have hinner : ∀ (fLo fHi : Message → BitVec 128),
        𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vLo =>
          ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vHi =>
          tableDraw D >>= fun g =>
          k (if hq : wirePrfMsg skPrf msg ∈ D then
              Function.update (layer2 D skPrf fLo fHi rest g) ⟨wirePrfMsg skPrf msg, hq⟩ (combinePrfAns vLo vHi)
            else layer2 D skPrf fLo fHi rest g)] =
        𝒮[tableDraw D >>= fun g => k (layer2 D skPrf fLo fHi rest g)] := by
      intro fLo fHi
      by_cases hmem : wirePrfMsg skPrf msg ∈ D
      · simp only [hmem, ↓reduceDIte]
        have hcomm : ∀ (v : BitVec 256) (g : D → BitVec 256),
            Function.update (layer2 D skPrf fLo fHi rest g) ⟨wirePrfMsg skPrf msg, hmem⟩ v =
            layer2 D skPrf fLo fHi rest (Function.update g ⟨wirePrfMsg skPrf msg, hmem⟩ v) := by
          intro v g; funext q
          by_cases hq : q = ⟨wirePrfMsg skPrf msg, hmem⟩
          · have hp : prfMsgFrame skPrf q.val = some msg := by rw [hq]; exact prfMsgFrame_wirePrfMsg skPrf msg
            rw [layer2_apply_eq, hp]; dsimp only
            rw [if_neg hmsgNot, hq, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hq, layer2_apply_eq, layer2_apply_eq]
            cases prfMsgFrame skPrf q.val with
            | none => exact (Function.update_of_ne hq v g).symm
            | some msg' =>
              by_cases hm' : msg' ∈ rest
              · simp [hm']
              · simp [hm', Function.update_of_ne hq]
        have hcomb :
            𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vLo =>
              ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun vHi =>
              tableDraw D >>= fun g =>
              k (layer2 D skPrf fLo fHi rest (Function.update g ⟨wirePrfMsg skPrf msg, hmem⟩ (combinePrfAns vLo vHi)))] =
            𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              tableDraw D >>= fun g =>
              k (layer2 D skPrf fLo fHi rest (Function.update g ⟨wirePrfMsg skPrf msg, hmem⟩ v))] := by
          simpa only [bind_assoc, pure_bind] using
            evalSPMF_bind_left uniform_combinePrfAns
              (fun v => tableDraw D >>= fun g =>
                k (layer2 D skPrf fLo fHi rest (Function.update g ⟨wirePrfMsg skPrf msg, hmem⟩ v)))
        simp_rw [hcomm]
        rw [hcomb]
        exact tableDraw_update_absorb D (wirePrfMsg skPrf msg) hmem (fun g => k (layer2 D skPrf fLo fHi rest g))
      · simp only [hmem, ↓reduceDIte]
        rw [evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 128) (by simp),
            evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 128) (by simp)]
    trans 𝒮[sampleFn rest 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun fLo =>
        sampleFn rest 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun fHi =>
        tableDraw D >>= fun g => k (layer2 D skPrf fLo fHi rest g)]
    · apply evalSPMF_bind_congr' _; intro fLo
      apply evalSPMF_bind_congr' _; intro fHi
      exact hinner fLo fHi
    · exact ih hndRest k

private theorem peel_layer0 {α : Type} (D : Finset Query) (sv : Seed → BitVec 128)
    (L : List Site) (hnd : L.Nodup)
    (hpw : L.Pairwise (fun s1 s2 => labelDepth (.inr s2) ≤ labelDepth (.inr s1)))
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L 0 ($ᵗ Node : ProbComp Node) >>= fun nv =>
      sampleFn L 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun nh =>
      tableDraw D >>= fun g => k (layer0 D sv nv nh L g)] =
    𝒮[tableDraw D >>= k] := by
  induction L generalizing k with
  | nil => simp [sampleFn, layer0]
  | cons s rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hpw
    rcases hnd with ⟨hsNot, hndRest⟩
    rcases hpw with ⟨hsMax, hpwRest⟩
    simp only [sampleFn, layer0, bind_assoc, pure_bind]
    have hnotPar : ∀ s' ∈ rest, Sum.inr s ∉ parents s' := fun s' hs' hpar => by
      have hlt := labelDepth_parent_lt s' hpar
      have hle := hsMax s' hs'
      omega
    have hnotParSelf : Sum.inr s ∉ parents s := fun hpar => by
      have hlt := labelDepth_parent_lt s hpar
      omega
    have hcqSelf : ∀ (vnd : Node) (vhi : BitVec 127) (fnv : Site → Node) (fnh : Site → BitVec 127),
        canonicalQuery ⟨sv, Function.update fnv s vnd, Function.update fnh s vhi⟩ s =
        canonicalQuery ⟨sv, fnv, fnh⟩ s := by
      intro vnd vhi fnv fnh
      unfold canonicalQuery
      congr 1
      apply List.map_congr_left
      intro u hu
      cases u with
      | inl sd => rfl
      | inr p =>
        have hne : p ≠ s := fun h => hnotParSelf (h ▸ hu)
        simp only [labelNode, siteVal, Function.update_of_ne hne]
    have hEqRest : ∀ (vnd : Node) (vhi : BitVec 127) (fnv : Site → Node) (fnh : Site → BitVec 127)
        (g : D → BitVec 256),
        layer0 D sv (Function.update fnv s vnd) (Function.update fnh s vhi) rest g =
        layer0 D sv fnv fnh rest g := by
      intro vnd vhi fnv fnh g; funext q
      rw [layer0_apply_eq, layer0_apply_eq]
      cases frame q.val with
      | none => rfl
      | some p =>
        rcases p with ⟨s', xs'⟩
        by_cases hmem : s' ∈ rest
        · have hne : s' ≠ s := fun h => hsNot (h ▸ hmem)
          have hmap : (parents s').map (labelNode ⟨sv, Function.update fnv s vnd, Function.update fnh s vhi⟩) =
              (parents s').map (labelNode ⟨sv, fnv, fnh⟩) := by
            apply List.map_congr_left; intro u hu
            cases u with
            | inl sd => rfl
            | inr sp =>
              have hne' : sp ≠ s := fun h => hnotPar s' hmem (h ▸ hu)
              simp only [labelNode, siteVal, Function.update_of_ne hne']
          simp only [hmem, true_and, hmap, Function.update_of_ne hne]
        · simp [hmem]
    simp_rw [Function.update_self, hcqSelf, hEqRest]
    trans 𝒮[sampleFn rest 0 ($ᵗ Node : ProbComp Node) >>= fun fnv =>
        sampleFn rest 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun fnh =>
        ($ᵗ Node : ProbComp Node) >>= fun vnd =>
        ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun vhi =>
        tableDraw D >>= fun g =>
        k (if hq : canonicalQuery ⟨sv, fnv, fnh⟩ s ∈ D then
            Function.update (layer0 D sv fnv fnh rest g) ⟨canonicalQuery ⟨sv, fnv, fnh⟩ s, hq⟩ (combineSiteAns vnd vhi)
          else layer0 D sv fnv fnh rest g)]
    · rw [evalSPMF_bind_bind_swap]
      apply evalSPMF_bind_congr' _; intro fnv
      trans 𝒮[($ᵗ Node : ProbComp Node) >>= fun vnd =>
          sampleFn rest 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun fnh =>
          ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun vhi =>
          tableDraw D >>= fun g =>
          k (if hq : canonicalQuery ⟨sv, fnv, fnh⟩ s ∈ D then
              Function.update (layer0 D sv fnv fnh rest g) ⟨canonicalQuery ⟨sv, fnv, fnh⟩ s, hq⟩ (combineSiteAns vnd vhi)
            else layer0 D sv fnv fnh rest g)]
      · apply evalSPMF_bind_congr' _; intro vnd
        exact evalSPMF_bind_bind_swap _ _ _
      · exact evalSPMF_bind_bind_swap _ _ _
    have hinner : ∀ (fnv : Site → Node) (fnh : Site → BitVec 127),
        𝒮[($ᵗ Node : ProbComp Node) >>= fun vnd =>
          ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun vhi =>
          tableDraw D >>= fun g =>
          k (if hq : canonicalQuery ⟨sv, fnv, fnh⟩ s ∈ D then
              Function.update (layer0 D sv fnv fnh rest g) ⟨canonicalQuery ⟨sv, fnv, fnh⟩ s, hq⟩ (combineSiteAns vnd vhi)
            else layer0 D sv fnv fnh rest g)] =
        𝒮[tableDraw D >>= fun g => k (layer0 D sv fnv fnh rest g)] := by
      intro fnv fnh
      set cq := canonicalQuery ⟨sv, fnv, fnh⟩ s
      by_cases hmem : cq ∈ D
      · simp only [hmem, ↓reduceDIte]
        have hcomm : ∀ (v : BitVec 256) (g : D → BitVec 256),
            Function.update (layer0 D sv fnv fnh rest g) ⟨cq, hmem⟩ v =
            layer0 D sv fnv fnh rest (Function.update g ⟨cq, hmem⟩ v) := by
          intro v g; funext q
          by_cases hq : q = ⟨cq, hmem⟩
          · subst hq
            have hfr : frame cq = some (s, (parents s).map (labelNode ⟨sv, fnv, fnh⟩)) :=
              frame_siteQuery s _ (List.length_map _)
            rw [Function.update_self, layer0_apply_eq, hfr]
            simp only [hsNot, false_and, ↓reduceIte, Function.update_self]
          · rw [Function.update_of_ne hq, layer0_apply_eq, layer0_apply_eq]
            cases frame q.val with
            | none => exact (Function.update_of_ne hq v g).symm
            | some p =>
              rcases p with ⟨s', xs'⟩
              by_cases hm' : s' ∈ rest ∧ xs' = (parents s').map (labelNode ⟨sv, fnv, fnh⟩)
              · simp [hm']
              · simp [hm', Function.update_of_ne hq]
        have hcomb :
            𝒮[($ᵗ Node : ProbComp Node) >>= fun vnd =>
              ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun vhi =>
              tableDraw D >>= fun g =>
              k (layer0 D sv fnv fnh rest (Function.update g ⟨cq, hmem⟩ (combineSiteAns vnd vhi)))] =
            𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              tableDraw D >>= fun g =>
              k (layer0 D sv fnv fnh rest (Function.update g ⟨cq, hmem⟩ v))] := by
          simpa only [bind_assoc, pure_bind] using
            evalSPMF_bind_left uniform_combineSiteAns
              (fun v => tableDraw D >>= fun g => k (layer0 D sv fnv fnh rest (Function.update g ⟨cq, hmem⟩ v)))
        simp_rw [hcomm]
        rw [hcomb]
        exact tableDraw_update_absorb D cq hmem (fun g => k (layer0 D sv fnv fnh rest g))
      · simp only [hmem, ↓reduceDIte]
        rw [evalSPMF_bind_const_of_probFailure_zero ($ᵗ Node) (by simp),
            evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 127) (by simp)]
    trans 𝒮[sampleFn rest 0 ($ᵗ Node : ProbComp Node) >>= fun fnv =>
        sampleFn rest 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun fnh =>
        tableDraw D >>= fun g => k (layer0 D sv fnv fnh rest g)]
    · apply evalSPMF_bind_congr' _; intro fnv
      apply evalSPMF_bind_congr' _; intro fnh
      exact hinner fnv fnh
    · exact ih hndRest hpwRest k

private theorem prfFrame_seeds_ne {skSeed : BitVec 128} {q : Query} {s0 s1 : Seed}
    (hf : prfFrame skSeed q = some (s0, some s1)) : s0 ≠ s1 := by
  unfold prfFrame prfFrameFromFields at hf
  dsimp only at hf
  split_ifs at hf
  · injection hf with hp; rcases Prod.mk.inj hp with ⟨rfl, hs1⟩
    injection hs1 with h1; subst h1
    intro heq; injection heq with _ _ _ hlf; have := congrArg Fin.val hlf; dsimp only at this; omega
  · injection hf with hp; rcases Prod.mk.inj hp with ⟨rfl, hs1⟩
    injection hs1 with h1; subst h1
    intro heq; injection heq with _ _ _ hci; have := congrArg Fin.val hci; dsimp only at this; omega
  · injection hf with hp; cases (Prod.mk.inj hp).2

private theorem peel_layer1 {α : Type} (D : Finset Query) (skSeed : BitVec 128) :
    ∀ (Q1 : List Query) (_hQnd : Q1.Nodup) (L : List Seed) (_hLnd : L.Nodup)
      (_hsub : ∀ q ∈ Q1, q ∈ D ∧
        ∀ s0 os1, prfFrame skSeed q = some (s0, os1) → s0 ∈ L ∧ ∀ s1, os1 = some s1 → s1 ∈ L)
      (k : (D → BitVec 256) → ProbComp α),
      𝒮[sampleFn L 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
        tableDraw D >>= fun g => k (layer1 D skSeed sv Q1 g)] =
      𝒮[tableDraw D >>= k] := by
  intro Q1
  induction Q1 with
  | nil =>
    intro _ L _ _ k
    simp only [layer1]
    exact evalSPMF_bind_const_of_probFailure_zero (sampleFn L 0 ($ᵗ BitVec 128)) (probFailure_sampleFn _ _ _) _
  | cons q0 rest ih =>
    intro hQnd L hLnd hsub k
    rw [List.nodup_cons] at hQnd
    rcases hQnd with ⟨hq0Not, hndRest⟩
    have hq0Mem : q0 ∈ D := (hsub q0 List.mem_cons_self).1
    cases hp0 : prfFrame skSeed q0 with
    | none =>
      have hEq : ∀ (sv : Seed → BitVec 128) (g : D → BitVec 256),
          layer1 D skSeed sv (q0 :: rest) g = layer1 D skSeed sv rest g := by
        intro sv g; funext q
        rw [layer1_apply_eq D skSeed sv (q0 :: rest) (List.nodup_cons.mpr ⟨hq0Not, hndRest⟩),
            layer1_apply_eq D skSeed sv rest hndRest]
        by_cases hq : q.val = q0
        · rw [if_pos (by rw [hq]; exact List.mem_cons_self), if_neg (by rwa [hq]), hq, hp0]
        · have hiff : q.val ∈ q0 :: rest ↔ q.val ∈ rest := by simp [hq]
          simp only [hiff]
      simp_rw [hEq]
      exact ih hndRest L hLnd (fun q hq => hsub q (List.mem_cons_of_mem q0 hq)) k
    | some p0 =>
      rcases p0 with ⟨s0, os1⟩
      obtain ⟨hs0L, hs1L⟩ := (hsub q0 List.mem_cons_self).2 s0 os1 hp0
      have hdisj : ∀ q ∈ rest, ∀ s0' os1', prfFrame skSeed q = some (s0', os1') →
          s0' ≠ s0 ∧ (∀ s1', os1' = some s1' → s1' ≠ s0) ∧
          (∀ s1, os1 = some s1 → s0' ≠ s1 ∧ ∀ s1', os1' = some s1' → s1' ≠ s1) := by
        intro q hq s0' os1' hp'
        have hqne : q ≠ q0 := fun h => hq0Not (h ▸ hq)
        have h0 := (wirePrf_of_prfFrame hp0).1
        have h0' := (wirePrf_of_prfFrame hp').1
        refine ⟨fun he => hqne (h0'.trans (he ▸ h0.symm)),
                fun s1' hs1' he => hqne (((wirePrf_of_prfFrame hp').2 s1' hs1').trans (he ▸ h0.symm)),
                fun s1 hs1 => ⟨fun he => hqne (h0'.trans (he ▸ ((wirePrf_of_prfFrame hp0).2 s1 hs1).symm)),
                  fun s1' hs1' he => hqne (((wirePrf_of_prfFrame hp').2 s1' hs1').trans (he ▸ ((wirePrf_of_prfFrame hp0).2 s1 hs1).symm))⟩⟩
      cases os1 with
      | none =>
        rw [evalSPMF_bind_left (sampleFn_erase L hLnd 0 ($ᵗ BitVec 128) s0 hs0L)]
        simp only [bind_assoc, pure_bind]
        have hStep : ∀ (v0 : BitVec 128) (f : Seed → BitVec 128) (g : D → BitVec 256),
            layer1 D skSeed (Function.update f s0 v0) (q0 :: rest) g =
            layer1 D skSeed f rest
              (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 ((g ⟨q0, hq0Mem⟩).extractLsb' 128 128))) := by
          intro v0 f g; funext q
          rw [layer1_apply_eq D skSeed _ (q0 :: rest) (List.nodup_cons.mpr ⟨hq0Not, hndRest⟩),
              layer1_apply_eq D skSeed f rest hndRest]
          by_cases hq : q = ⟨q0, hq0Mem⟩
          · subst hq
            rw [if_pos List.mem_cons_self, if_neg hq0Not, hp0]; dsimp only
            rw [Function.update_self, Function.update_self]
          · have hqne : q.val ≠ q0 := fun h => hq (Subtype.ext h)
            have hupd : Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 ((g ⟨q0, hq0Mem⟩).extractLsb' 128 128)) q = g q :=
              Function.update_of_ne hq _ g
            by_cases hqr : q.val ∈ rest
            · rw [if_pos (List.mem_cons_of_mem q0 hqr), if_pos hqr, hupd]
              cases hp' : prfFrame skSeed q.val with
              | none => rfl
              | some p' =>
                rcases p' with ⟨s0', os1'⟩
                have hd := hdisj q.val hqr s0' os1' hp'
                cases os1' with
                | none => simp only [Function.update_of_ne hd.1]
                | some s1' => simp only [Function.update_of_ne hd.1, Function.update_of_ne (hd.2.1 s1' rfl)]
            · have hnot : q.val ∉ q0 :: rest := by simp [hqne, hqr]
              rw [if_neg hnot, if_neg hqr, hupd]
        simp_rw [hStep]
        rw [evalSPMF_bind_bind_swap]
        have hinner : ∀ f : Seed → BitVec 128,
            𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 => tableDraw D >>= fun g =>
              k (layer1 D skSeed f rest
                (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 ((g ⟨q0, hq0Mem⟩).extractLsb' 128 128))))] =
            𝒮[tableDraw D >>= fun g => k (layer1 D skSeed f rest g)] := fun f =>
          tableDraw_update_lo_absorb D q0 hq0Mem (fun g => k (layer1 D skSeed f rest g))
        rw [evalSPMF_bind_congr' _ hinner]
        refine ih hndRest (L.erase s0) (hLnd.erase s0) (fun q hq => ?_) k
        obtain ⟨hqD, hqS⟩ := hsub q (List.mem_cons_of_mem q0 hq)
        refine ⟨hqD, fun s0' os1' hp' => ?_⟩
        obtain ⟨h0L, h1L⟩ := hqS s0' os1' hp'
        have hd := hdisj q hq s0' os1' hp'
        exact ⟨(List.mem_erase_of_ne hd.1).mpr h0L, fun s1' hs1' => (List.mem_erase_of_ne (hd.2.1 s1' hs1')).mpr (h1L s1' hs1')⟩
      | some s1 =>
        have hs01 : s0 ≠ s1 := prfFrame_seeds_ne hp0
        have hs1L' : s1 ∈ L.erase s0 := (List.mem_erase_of_ne hs01.symm).mpr (hs1L s1 rfl)
        have herase2 :
            𝒮[sampleFn L 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))] =
            𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
              ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
              sampleFn ((L.erase s0).erase s1) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun f =>
              pure (Function.update (Function.update f s1 v1) s0 v0)] := by
          rw [sampleFn_erase L hLnd 0 _ s0 hs0L]
          apply evalSPMF_bind_congr' _; intro v0
          simpa only [bind_assoc, pure_bind] using
            evalSPMF_bind_left (sampleFn_erase (L.erase s0) (hLnd.erase s0) 0 _ s1 hs1L')
              (fun f => pure (Function.update f s0 v0))
        rw [evalSPMF_bind_left herase2]
        simp only [bind_assoc, pure_bind]
        have hStep : ∀ (v0 v1 : BitVec 128) (f : Seed → BitVec 128) (g : D → BitVec 256),
            layer1 D skSeed (Function.update (Function.update f s1 v1) s0 v0) (q0 :: rest) g =
            layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)) := by
          intro v0 v1 f g; funext q
          rw [layer1_apply_eq D skSeed _ (q0 :: rest) (List.nodup_cons.mpr ⟨hq0Not, hndRest⟩),
              layer1_apply_eq D skSeed f rest hndRest]
          by_cases hq : q = ⟨q0, hq0Mem⟩
          · subst hq
            rw [if_pos List.mem_cons_self, if_neg hq0Not, hp0]; dsimp only
            rw [Function.update_self, Function.update_of_ne hs01.symm, Function.update_self, Function.update_self]
          · have hqne : q.val ≠ q0 := fun h => hq (Subtype.ext h)
            have hupd : Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1) q = g q :=
              Function.update_of_ne hq _ g
            by_cases hqr : q.val ∈ rest
            · rw [if_pos (List.mem_cons_of_mem q0 hqr), if_pos hqr, hupd]
              cases hp' : prfFrame skSeed q.val with
              | none => rfl
              | some p' =>
                rcases p' with ⟨s0', os1'⟩
                have hd := hdisj q.val hqr s0' os1' hp'
                cases os1' with
                | none => simp only [Function.update_of_ne hd.1, Function.update_of_ne (hd.2.2 s1 rfl).1]
                | some s1' =>
                  simp only [Function.update_of_ne hd.1, Function.update_of_ne (hd.2.2 s1 rfl).1,
                             Function.update_of_ne (hd.2.1 s1' rfl), Function.update_of_ne ((hd.2.2 s1 rfl).2 s1' rfl)]
            · have hnot : q.val ∉ q0 :: rest := by simp [hqne, hqr]
              rw [if_neg hnot, if_neg hqr, hupd]
        simp_rw [hStep]
        trans 𝒮[sampleFn ((L.erase s0).erase s1) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun f =>
            ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
            ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
            tableDraw D >>= fun g =>
            k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))]
        · trans 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
              sampleFn ((L.erase s0).erase s1) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun f =>
              ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
              tableDraw D >>= fun g =>
              k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))]
          · apply evalSPMF_bind_congr' _; intro v0
            exact evalSPMF_bind_bind_swap _ _ _
          · exact evalSPMF_bind_bind_swap _ _ _
        have hinner : ∀ f : Seed → BitVec 128,
            𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
              ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
              tableDraw D >>= fun g =>
              k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))] =
            𝒮[tableDraw D >>= fun g => k (layer1 D skSeed f rest g)] := by
          intro f
          have hcomb :
              𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v0 =>
                ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun v1 =>
                tableDraw D >>= fun g =>
                k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ (combinePrfAns v0 v1)))] =
              𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
                tableDraw D >>= fun g =>
                k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ v))] := by
            simpa only [bind_assoc, pure_bind] using
              evalSPMF_bind_left uniform_combinePrfAns
                (fun v => tableDraw D >>= fun g => k (layer1 D skSeed f rest (Function.update g ⟨q0, hq0Mem⟩ v)))
          rw [hcomb]
          exact tableDraw_update_absorb D q0 hq0Mem (fun g => k (layer1 D skSeed f rest g))
        rw [evalSPMF_bind_congr' _ hinner]
        refine ih hndRest ((L.erase s0).erase s1) ((hLnd.erase s0).erase s1) (fun q hq => ?_) k
        obtain ⟨hqD, hqS⟩ := hsub q (List.mem_cons_of_mem q0 hq)
        refine ⟨hqD, fun s0' os1' hp' => ?_⟩
        obtain ⟨h0L, h1L⟩ := hqS s0' os1' hp'
        have hd := hdisj q hq s0' os1' hp'
        exact ⟨(List.mem_erase_of_ne (hd.2.2 s1 rfl).1).mpr ((List.mem_erase_of_ne hd.1).mpr h0L),
          fun s1' hs1' => (List.mem_erase_of_ne ((hd.2.2 s1 rfl).2 s1' hs1')).mpr ((List.mem_erase_of_ne (hd.2.1 s1' hs1')).mpr (h1L s1' hs1'))⟩

private theorem layer1_congr_at (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer1 D skSeed sv Q1 g1 q = layer1 D skSeed sv Q1 g2 q := by
  rw [layer1_apply_eq D skSeed sv Q1 hnd, layer1_apply_eq D skSeed sv Q1 hnd, hg]

private theorem layer0_congr_at (D : Finset Query) (sv : Seed → BitVec 128) (nv : Site → Node)
    (nh : Site → BitVec 127) (L : List Site) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer0 D sv nv nh L g1 q = layer0 D sv nv nh L g2 q := by
  rw [layer0_apply_eq, layer0_apply_eq, hg]

private theorem layer2_congr_at (D : Finset Query) (skPrf : BitVec 128)
    (rLo rHi : Message → BitVec 128) (L : List Message) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer2 D skPrf rLo rHi L g1 q = layer2 D skPrf rLo rHi L g2 q := by
  rw [layer2_apply_eq, layer2_apply_eq, hg]

private theorem layer3_congr_at {mFts : Nat} (hmFts : mFts < 2 ^ 32) (D : Finset Query)
    (rLo : Message → BitVec 128) (ftsRaw : Message → Fin mFts → BitVec 256)
    (L : List Message) {g1 g2 : D → BitVec 256} {q : D} (hg : g1 q = g2 q) :
    layer3 mFts D rLo ftsRaw L g1 q = layer3 mFts D rLo ftsRaw L g2 q := by
  rw [layer3_apply_eq hmFts, layer3_apply_eq hmFts, hg]

attribute [local irreducible] layer1 layer0 layer2 layer3 layer4

/-- **Full-Overlay Law**: Sampling `ω ← sampleFullSecretsForSk mFts mWots D sk` and `g ← tableDraw D`,
    then applying `fullOverlay (extend D ∅ g) ω` restricted to `D`, has the exact law of `tableDraw D`. -/
theorem fullOverlay_law {α : Type} {mFts mWots : Nat} (hmFts : mFts < 2 ^ 32)
    (hmWots : mWots ≤ 2 ^ 24) (D : Finset Query) (sk : SecretKey)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFullSecretsForSk mFts mWots D sk >>= fun ω => tableDraw D >>= fun g =>
      k (fun q => fullOverlay (extend D ∅ g) ω q.val)] =
    𝒮[tableDraw D >>= k] := by
  classical
  simp only [sampleFullSecretsForSk, bind_assoc, pure_bind]
  simp_rw [fullOverlay_eq_layers hmFts hmWots]
  set Q1 := (D.filter fun q => (prfFrame (skSeedOf sk) q).isSome).toList
  have hQ1nd : Q1.Nodup := Finset.nodup_toList _
  have h4 : ∀ (sv : Seed → BitVec 128) (nv : Site → Node) (nh : Site → BitVec 127)
      (rLo rHi : Message → BitVec 128) (ftsRaw : Message → Fin mFts → BitVec 256),
      𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec mWots) >>= fun wotsRaw =>
        tableDraw D >>= fun g =>
        k (layer4 mWots D nv wotsRaw (listWots D)
            (layer3 mFts D rLo ftsRaw (listMsg D)
              (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
                (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))))] =
      𝒮[tableDraw D >>= fun g =>
        k (layer3 mFts D rLo ftsRaw (listMsg D)
            (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
              (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))))] := by
    intro sv nv nh rLo rHi ftsRaw
    have hcomm : ∀ (wotsRaw : WotsLeaf → Fin mWots → BitVec 256) (g : D → BitVec 256),
        layer4 mWots D nv wotsRaw (listWots D)
          (layer3 mFts D rLo ftsRaw (listMsg D)
            (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
              (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))) =
        layer3 mFts D rLo ftsRaw (listMsg D)
          (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
            (layer0 D sv nv nh (listSite D)
              (layer1 D (skSeedOf sk) sv Q1 (layer4 mWots D nv wotsRaw (listWots D) g)))) := by
      intro wotsRaw g; funext q
      cases hwf : wotsFrame q.val with
      | none =>
        rw [layer4_of_none hmWots _ _ _ _ _ hwf]
        exact layer3_congr_at hmFts _ _ _ _
          (layer2_congr_at _ _ _ _ _
            (layer0_congr_at _ _ _ _ _
              (layer1_congr_at _ _ _ _ hQ1nd (layer4_of_none hmWots _ _ _ _ _ hwf).symm)))
      | some p =>
        have htag : queryTag q.val = TAG_H_WOTS := queryTag_of_wotsFrame hwf
        have h3 : hMsgFrame q.val = none := by
          cases h : hMsgFrame q.val with | none => rfl | some r =>
            have := queryTag_of_hMsgFrame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_H_MSG] at this
        have h2 : prfMsgFrame (skPrfOf sk) q.val = none := by
          cases h : prfMsgFrame (skPrfOf sk) q.val with | none => rfl | some r =>
            have := (queryTag_of_prfMsgFrame h).1; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF_MSG] at this
        have h0 : frame q.val = none := by
          cases h : frame q.val with | none => rfl | some r =>
            have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_CIRCUIT] at this
        have h1 : prfFrame (skSeedOf sk) q.val = none := by
          cases h : prfFrame (skSeedOf sk) q.val with | none => rfl | some r =>
            have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF] at this
        rw [layer3_of_none hmFts _ _ _ _ _ h3, layer2_of_none _ _ _ _ _ _ h2,
            layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1,
            layer4_apply_eq hmWots, layer4_apply_eq hmWots, hwf]; dsimp only
        rw [layer3_of_none hmFts _ _ _ _ _ h3, layer2_of_none _ _ _ _ _ _ h2,
            layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    simp_rw [hcomm]
    exact peel_layer4 hmWots D nv (listWots D) (listWots_nodup D)
      (fun g => k (layer3 mFts D rLo ftsRaw (listMsg D)
        (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
          (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))))
  have h3 : ∀ (sv : Seed → BitVec 128) (nv : Site → Node) (nh : Site → BitVec 127)
      (rLo rHi : Message → BitVec 128),
      𝒮[sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts) >>= fun ftsRaw =>
        tableDraw D >>= fun g =>
        k (layer3 mFts D rLo ftsRaw (listMsg D)
            (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
              (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))))] =
      𝒮[tableDraw D >>= fun g =>
        k (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
            (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))] := by
    intro sv nv nh rLo rHi
    have hcomm : ∀ (ftsRaw : Message → Fin mFts → BitVec 256) (g : D → BitVec 256),
        layer3 mFts D rLo ftsRaw (listMsg D)
          (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
            (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))) =
        layer2 D (skPrfOf sk) rLo rHi (listMsg D)
          (layer0 D sv nv nh (listSite D)
            (layer1 D (skSeedOf sk) sv Q1 (layer3 mFts D rLo ftsRaw (listMsg D) g))) := by
      intro ftsRaw g; funext q
      cases hmf : hMsgFrame q.val with
      | none =>
        rw [layer3_of_none hmFts _ _ _ _ _ hmf]
        exact layer2_congr_at _ _ _ _ _
          (layer0_congr_at _ _ _ _ _
            (layer1_congr_at _ _ _ _ hQ1nd (layer3_of_none hmFts _ _ _ _ _ hmf).symm))
      | some p =>
        have htag : queryTag q.val = TAG_H_MSG := queryTag_of_hMsgFrame hmf
        have h2 : prfMsgFrame (skPrfOf sk) q.val = none := by
          cases h : prfMsgFrame (skPrfOf sk) q.val with | none => rfl | some r =>
            have := (queryTag_of_prfMsgFrame h).1; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF_MSG] at this
        have h0 : frame q.val = none := by
          cases h : frame q.val with | none => rfl | some r =>
            have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_H_MSG, TAG_CIRCUIT] at this
        have h1 : prfFrame (skSeedOf sk) q.val = none := by
          cases h : prfFrame (skSeedOf sk) q.val with | none => rfl | some r =>
            have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF] at this
        rw [layer2_of_none _ _ _ _ _ _ h2, layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1,
            layer3_apply_eq hmFts, layer3_apply_eq hmFts, hmf]; dsimp only
        rw [layer2_of_none _ _ _ _ _ _ h2, layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    simp_rw [hcomm]
    exact peel_layer3 hmFts D rLo (listMsg D) (listMsg_nodup D)
      (fun g => k (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
        (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))))
  have h2 : ∀ (sv : Seed → BitVec 128) (nv : Site → Node) (nh : Site → BitVec 127),
      𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rLo =>
        sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rHi =>
        tableDraw D >>= fun g =>
        k (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
            (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))] =
      𝒮[tableDraw D >>= fun g =>
        k (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))] := by
    intro sv nv nh
    have hcomm : ∀ (rLo rHi : Message → BitVec 128) (g : D → BitVec 256),
        layer2 D (skPrfOf sk) rLo rHi (listMsg D)
          (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)) =
        layer0 D sv nv nh (listSite D)
          (layer1 D (skSeedOf sk) sv Q1 (layer2 D (skPrfOf sk) rLo rHi (listMsg D) g)) := by
      intro rLo rHi g; funext q
      cases hpf : prfMsgFrame (skPrfOf sk) q.val with
      | none =>
        rw [layer2_of_none _ _ _ _ _ _ hpf]
        exact layer0_congr_at _ _ _ _ _
          (layer1_congr_at _ _ _ _ hQ1nd (layer2_of_none _ _ _ _ _ _ hpf).symm)
      | some msg =>
        have htag : queryTag q.val = TAG_PRF_MSG := (queryTag_of_prfMsgFrame hpf).1
        have h0 : frame q.val = none := by
          cases h : frame q.val with | none => rfl | some r =>
            have := queryTag_eq_zero_of_frame h; rw [htag] at this; simp [TAG_PRF_MSG, TAG_CIRCUIT] at this
        have h1 : prfFrame (skSeedOf sk) q.val = none := by
          cases h : prfFrame (skSeedOf sk) q.val with | none => rfl | some r =>
            have := queryTag_eq_prf_of_prfFrame h; rw [htag] at this; simp [TAG_PRF_MSG, TAG_PRF] at this
        rw [layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1,
            layer2_apply_eq, layer2_apply_eq, hpf]; dsimp only
        rw [layer0_of_none _ _ _ _ _ _ h0, layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    simp_rw [hcomm]
    exact peel_layer2 D (skPrfOf sk) (listMsg D) (listMsg_nodup D)
      (fun g => k (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))
  have h0 : ∀ (sv : Seed → BitVec 128),
      𝒮[sampleFn (listSite D) 0 ($ᵗ Node : ProbComp Node) >>= fun nv =>
        sampleFn (listSite D) 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun nh =>
        tableDraw D >>= fun g =>
        k (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))] =
      𝒮[tableDraw D >>= fun g => k (layer1 D (skSeedOf sk) sv Q1 g)] := by
    intro sv
    have hcomm : ∀ (nv : Site → Node) (nh : Site → BitVec 127) (g : D → BitVec 256),
        layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g) =
        layer1 D (skSeedOf sk) sv Q1 (layer0 D sv nv nh (listSite D) g) := by
      intro nv nh g; funext q
      cases hfr : frame q.val with
      | none =>
        rw [layer0_of_none _ _ _ _ _ _ hfr]
        exact layer1_congr_at _ _ _ _ hQ1nd (layer0_of_none _ _ _ _ _ _ hfr).symm
      | some p =>
        have h1 : prfFrame (skSeedOf sk) q.val = none := prfFrame_eq_none_of_frame hfr
        rw [layer1_of_none _ _ _ Q1 hQ1nd _ h1, layer0_apply_eq, layer0_apply_eq, hfr]; dsimp only
        rw [layer1_of_none _ _ _ Q1 hQ1nd _ h1]
    simp_rw [hcomm]
    exact peel_layer0 D sv (listSite D) (listSite_nodup D) (listSite_pairwise D)
      (fun g => k (layer1 D (skSeedOf sk) sv Q1 g))
  trans 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
      tableDraw D >>= fun g => k (layer1 D (skSeedOf sk) sv Q1 g)]
  · apply evalSPMF_bind_congr' _; intro sv
    trans 𝒮[sampleFn (listSite D) 0 ($ᵗ Node : ProbComp Node) >>= fun nv =>
        sampleFn (listSite D) 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun nh =>
        tableDraw D >>= fun g => k (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))]
    · apply evalSPMF_bind_congr' _; intro nv
      apply evalSPMF_bind_congr' _; intro nh
      trans 𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rLo =>
          sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun rHi =>
          tableDraw D >>= fun g => k (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
            (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g)))]
      · apply evalSPMF_bind_congr' _; intro rLo
        apply evalSPMF_bind_congr' _; intro rHi
        trans 𝒮[sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts) >>= fun ftsRaw =>
            tableDraw D >>= fun g => k (layer3 mFts D rLo ftsRaw (listMsg D)
              (layer2 D (skPrfOf sk) rLo rHi (listMsg D)
                (layer0 D sv nv nh (listSite D) (layer1 D (skSeedOf sk) sv Q1 g))))]
        · apply evalSPMF_bind_congr' _; intro ftsRaw
          exact h4 sv nv nh rLo rHi ftsRaw
        · exact h3 sv nv nh rLo rHi
      · exact h2 sv nv nh
    · exact h0 sv
  · refine peel_layer1 D (skSeedOf sk) Q1 (Finset.nodup_toList _) (listSeed D) (listSeed_nodup D) ?_ k
    intro q hq
    have hqD : q ∈ D := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).1
    exact ⟨hqD, fun s0 os1 hp =>
      let ⟨h0, h1⟩ := mem_domSeed_of_prfFrame hqD hp
      ⟨(mem_listSeed D s0).mpr h0, fun s1 hs1 => (mem_listSeed D s1).mpr (h1 s1 hs1)⟩⟩

/-! #### 4c (cont.). Pure Secret Signing `signFromSecrets` and `fullOverlay` Evaluation -/

/-- Pure deterministic signing from `ω : FullSecrets mFts mWots` (zero dependency on `base`!). -/
noncomputable def signFromSecrets {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) :
    Option (Bytes S_BYTES) :=
  match firstSome decodeHMsg mFts (ω.ftsRaw msg) with
  | none => none
  | some (ctrFts, gd) =>
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      let w0 := firstSome (decodeWots 0) (htSearchCap mWots 0)
        (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos)))
      let w1 := firstSome (decodeWots 1) (htSearchCap mWots 1)
        (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos)))
      let w2 := firstSome (decodeWots 2) (htSearchCap mWots 2)
        (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos)))
      let w3 := firstSome (decodeWots 3) (htSearchCap mWots 3)
        (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos)))
      match w0, w1, w2, w3 with
      | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
          let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
          let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
          some (encodeSig {
            r := ω.rLo msg
            nodes := canonicalSigNodes ω.v gd cws
            ctrFts := BitVec.ofNat 26 ctrFts
            ctrsHt := fun l => BitVec.ofNat 24 (ctrs l)
          })
      | _, _, _, _ => none

private theorem eval_keygenIdeal_honest_bg {h : Hash} {sk : SecretKey} {v : CircuitVals}
    (hag : AgreesOnCircuit h (skSeedOf sk) v) :
    evalWithAnswerFn h (keygenIdeal sk) = some (nodeLo (v.nv topRootSite)) := by
  unfold keygenIdeal
  rw [evalWithAnswerFn_bind]
  have hth := (eval_treehashM_ht_honest hag ⟨3, by decide⟩ ⟨0, by decide⟩ none none trivial (htHeight 3) le_rfl 0 (by decide)).1
  generalize hres : evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = res
  rw [hres] at hth
  rcases res with ⟨root, a, s⟩
  dsimp only at hth ⊢
  simp only [evalWithAnswerFn_pure, hth, htTreeLabel_topRootSite, siteVal, nodeLo_nz]

theorem eval_keygenIdeal_fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) :
    evalWithAnswerFn (fullOverlay base ω) (keygenIdeal ω.sk) = some (nodeLo (ω.v.nv topRootSite)) :=
  eval_keygenIdeal_honest_bg (fullOverlay_agrees base ω)

private theorem eval_signHtLoop_isSome_of_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (accNodes : List Node)
    (hall : ∀ l : Fin D_LAYERS,
      let w := wotsLeafOfPos l pos
      (evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
        (decodeWots l.val) (htMaxCtr l.val) 0)).isSome) :
    (evalWithAnswerFn h (signHtLoop skSeed D_LAYERS pos.val (v.nv (forestRootSite pos)) accNodes [])).isSome := by
  let curMsg : (rem : Nat) → rem ≤ 4 → Node := fun rem _ =>
    if h4 : rem = 4 then v.nv (forestRootSite pos)
    else
      let prevL : Fin D_LAYERS := ⟨3 - rem, by unfold D_LAYERS; omega⟩
      siteVal v (htTreeLabel prevL ⟨htTree prevL.val pos.val, htTree_lt prevL.val prevL.isLt pos.isLt⟩
        (htHeight prevL.val) 0 le_rfl (by simp))
  have hsome : ∀ (rem : Nat) (hrem : rem ≤ 4) (accN : List Node) (accC : List (BitVec 24)),
      (evalWithAnswerFn h (signHtLoop skSeed rem (pos.val / 2 ^ htBitOffset (4 - rem))
        (curMsg rem hrem) accN accC)).isSome := by
    intro rem
    induction rem with
    | zero => intro _ _ _; simp [signHtLoop]
    | succ rem ih =>
      intro hrem accN accC
      unfold signHtLoop
      rw [evalWithAnswerFn_bind]
      set l : Fin D_LAYERS := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩
      set w := wotsLeafOfPos l pos
      have hl_eq : l.val = 4 - (rem + 1) := rfl
      have htree_eq : (pos.val / 2 ^ htBitOffset (4 - (rem + 1))) / 2 ^ htHeight l.val = w.tree.val := by
        rw [← hl_eq, ht_remPos_div]; rfl
      have hleaf_eq : (pos.val / 2 ^ htBitOffset (4 - (rem + 1))) % 2 ^ htHeight l.val = w.leaf.val := by
        rw [← hl_eq, ht_remPos_mod]; rfl
      have hcur_eq : curMsg (rem + 1) hrem = v.nv (honestMsgSite w) := by
        by_cases hrem3 : rem = 3
        · subst hrem3
          have hl0 : l = ⟨0, by decide⟩ := Fin.ext (by dsimp only [l, D_LAYERS])
          simp only [curMsg, ↓reduceDIte, w, hl0, honestMsgSite_wotsLeafOfPos_zero]
        · have hne4 : rem + 1 ≠ 4 := by omega
          have hl_mk : l = ⟨(3 - (rem + 1)) + 1, by unfold D_LAYERS; omega⟩ :=
            Fin.ext (by simp only [hl_eq]; omega)
          simp only [curMsg, hne4, ↓reduceDIte, w, hl_mk]
          rw [siteVal_htTreeLabel_top v _ (by simp only; omega)]
          rw [honestMsgSite_wotsLeafOfPos_succ (3 - (rem + 1)) (by omega) pos, htTreeLabel_top]
      have hfnEq :
          (fun c => wireHWots l.val ((pos.val / 2 ^ htBitOffset (4 - (rem + 1))) / 2 ^ htHeight l.val)
            ((pos.val / 2 ^ htBitOffset (4 - (rem + 1))) % 2 ^ htHeight l.val) c (curMsg (rem + 1) hrem)) =
          (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w))) := by
        funext c; rw [htree_eq, hleaf_eq, hcur_eq]
      have hsearchEq := congrArg (fun f => searchLoop f (decodeWots l.val) (htMaxCtr l.val) 0) hfnEq
      rw [hsearchEq]
      obtain ⟨⟨ctrL, vHt⟩, hfound⟩ := Option.isSome_iff_exists.mp (hall l)
      rw [hfound]
      dsimp only
      rw [evalWithAnswerFn_bind]
      obtain ⟨_, _, hdecW⟩ := evalWithAnswerFn_searchLoop_some h _ (decodeWots l.val) (htMaxCtr l.val) 0 ctrL vHt hfound
      have hvalW := ((decodeWots_some_iff l.val _ vHt).mp hdecW).2
      have hsv : validSaveV l.val (some (htVf vHt)) := htVf_validSaveV hvalW
      rw [htree_eq, hleaf_eq]
      have hth := eval_treehashM_ht_honest hag l w.tree (some w.leaf.val) (some (htVf vHt)) hsv (htHeight l.val) le_rfl 0 (by simp)
      generalize hthEq : evalWithAnswerFn h (treehashM skSeed l.val w.tree.val (some w.leaf.val) (some (htVf vHt)) (htHeight l.val) 0) = th
      rw [hthEq] at hth
      rcases th with ⟨nextRoot, authL, chainsL⟩
      dsimp only at hth ⊢
      have htreeNext : w.tree.val = pos.val / 2 ^ htBitOffset (4 - rem) := by
        by_cases hrem0 : rem = 0
        · subst hrem0
          have hl3 : l.val = 3 := by dsimp only [l, D_LAYERS]
          change htTree l.val pos.val = pos.val / 2 ^ htBitOffset 4
          rw [hl3, htTree_three_eq_zero pos.isLt]
          exact (Nat.div_eq_of_lt (by simp only [htBitOffset, H_TOTAL]; exact pos.isLt)).symm
        · have hlLt3 : l.val < 3 := by omega
          have h4eq : 4 - rem = l.val + 1 := by omega
          rw [h4eq]
          exact ht_remPos_next l.val hlLt3 pos.val
      have hrootNext : nextRoot = curMsg rem (by omega) := by
        rw [hth.1]
        have hne4 : rem ≠ 4 := by omega
        simp only [curMsg, hne4, ↓reduceDIte]
        have hlEq : l = ⟨3 - rem, by unfold D_LAYERS; omega⟩ := Fin.ext (by dsimp only [l, D_LAYERS]; omega)
        have hfn : ∀ l1 l2 : Fin D_LAYERS, l1 = l2 →
            siteVal v (htTreeLabel l1 (wotsLeafOfPos l1 pos).tree (htHeight l1.val) 0 le_rfl (by simp)) =
            siteVal v (htTreeLabel l2 (wotsLeafOfPos l2 pos).tree (htHeight l2.val) 0 le_rfl (by simp)) := by
          rintro l1 _ rfl; rfl
        exact hfn l ⟨3 - rem, by unfold D_LAYERS; omega⟩ hlEq
      rw [htreeNext, hrootNext]
      exact ih (by omega) _ _
  have h4 := hsome 4 le_rfl accNodes []
  simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, curMsg, ↓reduceDIte] at h4
  have h4Eq : signHtLoop skSeed 4 pos.val (v.nv (forestRootSite pos)) accNodes [] =
      signHtLoop skSeed D_LAYERS pos.val (v.nv (forestRootSite pos)) accNodes [] :=
    congrArg (fun d => signHtLoop skSeed d pos.val (v.nv (forestRootSite pos)) accNodes []) (rfl : (4 : Nat) = D_LAYERS)
  rwa [h4Eq] at h4

private theorem eval_signHtLoop_fullOverlay (base : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (pos : Fin (2 ^ H_TOTAL)) (accNodes : List Node) :
    let h := fullOverlay base ω
    let w0 := firstSome (decodeWots 0) (htSearchCap M_WOTS 0)
      (vecPrefix (htSearchCap M_WOTS 0) (htSearchCap_le M_WOTS 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos)))
    let w1 := firstSome (decodeWots 1) (htSearchCap M_WOTS 1)
      (vecPrefix (htSearchCap M_WOTS 1) (htSearchCap_le M_WOTS 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos)))
    let w2 := firstSome (decodeWots 2) (htSearchCap M_WOTS 2)
      (vecPrefix (htSearchCap M_WOTS 2) (htSearchCap_le M_WOTS 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos)))
    let w3 := firstSome (decodeWots 3) (htSearchCap M_WOTS 3)
      (vecPrefix (htSearchCap M_WOTS 3) (htSearchCap_le M_WOTS 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos)))
    evalWithAnswerFn h (signHtLoop (skSeedOf ω.sk) D_LAYERS pos.val (ω.v.nv (forestRootSite pos)) accNodes []) =
      match w0, w1, w2, w3 with
      | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
          let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
          let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
          some (accNodes ++ (List.finRange D_LAYERS).flatMap (fun l =>
            let w := wotsLeafOfPos l pos
            canonicalHtLayerNodes ω.v l w.tree w.leaf (cws l)),
            (List.finRange D_LAYERS).map (fun l => BitVec.ofNat 24 (ctrs l)))
      | _, _, _, _ => none := by
  dsimp only
  have hag : AgreesOnCircuit (fullOverlay base ω) (skSeedOf ω.sk) ω.v := fullOverlay_agrees base ω
  have hwSearch : ∀ l : Fin D_LAYERS,
      let w := wotsLeafOfPos l pos
      evalWithAnswerFn (fullOverlay base ω)
        (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (ω.v.nv (honestMsgSite w)))
          (decodeWots l.val) (htMaxCtr l.val) 0) =
        firstSome (decodeWots l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) (ω.wotsRaw w)) := by
    intro l
    dsimp only
    let k := htSearchCap M_WOTS l.val
    have hkEq : htMaxCtr l.val = k := (htSearchCap_M_WOTS l.val l.isLt).symm
    have hev := eval_searchLoop_eq_firstSome (fullOverlay base ω)
      (fun c => wireHWots l.val (wotsLeafOfPos l pos).tree.val (wotsLeafOfPos l pos).leaf.val c
        (ω.v.nv (honestMsgSite (wotsLeafOfPos l pos))))
      (decodeWots l.val) k 0
      (vecPrefix k (htSearchCap_le M_WOTS l.val) (ω.wotsRaw (wotsLeafOfPos l pos)))
      (fun c hc => by
        rw [Nat.zero_add]
        exact fullOverlay_wireHWots M_WOTS_le_pow24 base ω (wotsLeafOfPos l pos) c hc)
    rw [hkEq, hev]
    cases firstSome (decodeWots l.val) k (vecPrefix k (htSearchCap_le M_WOTS l.val) (ω.wotsRaw (wotsLeafOfPos l pos))) <;> simp
  generalize hh : fullOverlay base ω = h at hag hwSearch ⊢
  cases hht : evalWithAnswerFn h (signHtLoop (skSeedOf ω.sk) D_LAYERS pos.val (ω.v.nv (forestRootSite pos)) accNodes []) with
  | some res =>
    rcases res with ⟨allNodes, ctrsHt⟩
    obtain ⟨ctrs, cws, hS, hN, hC⟩ := eval_signHtLoop_honest hag pos accNodes allNodes ctrsHt hht
    have hS' : ∀ l : Fin D_LAYERS,
        firstSome (decodeWots l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) (ω.wotsRaw (wotsLeafOfPos l pos))) =
          some (ctrs l, cws l) :=
      fun l => (hwSearch l).symm.trans (hS l)
    rw [hS' ⟨0, by decide⟩, hS' ⟨1, by decide⟩, hS' ⟨2, by decide⟩, hS' ⟨3, by decide⟩]
    dsimp only
    have hctrsEq : ![ctrs ⟨0, by decide⟩, ctrs ⟨1, by decide⟩, ctrs ⟨2, by decide⟩, ctrs ⟨3, by decide⟩] = ctrs := by
      funext l; fin_cases l <;> rfl
    have hcwsEq : ![cws ⟨0, by decide⟩, cws ⟨1, by decide⟩, cws ⟨2, by decide⟩, cws ⟨3, by decide⟩] = cws := by
      funext l; fin_cases l <;> rfl
    rw [hctrsEq, hcwsEq, hN, hC]
  | none =>
    by_contra hne
    generalize hw0 : firstSome (decodeWots 0) (htSearchCap M_WOTS 0)
      (vecPrefix (htSearchCap M_WOTS 0) (htSearchCap_le M_WOTS 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos))) = o0 at hne
    generalize hw1 : firstSome (decodeWots 1) (htSearchCap M_WOTS 1)
      (vecPrefix (htSearchCap M_WOTS 1) (htSearchCap_le M_WOTS 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos))) = o1 at hne
    generalize hw2 : firstSome (decodeWots 2) (htSearchCap M_WOTS 2)
      (vecPrefix (htSearchCap M_WOTS 2) (htSearchCap_le M_WOTS 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos))) = o2 at hne
    generalize hw3 : firstSome (decodeWots 3) (htSearchCap M_WOTS 3)
      (vecPrefix (htSearchCap M_WOTS 3) (htSearchCap_le M_WOTS 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos))) = o3 at hne
    rcases o0 with _ | ⟨c0, cw0⟩; · exact hne rfl
    rcases o1 with _ | ⟨c1, cw1⟩; · exact hne rfl
    rcases o2 with _ | ⟨c2, cw2⟩; · exact hne rfl
    rcases o3 with _ | ⟨c3, cw3⟩; · exact hne rfl
    have hall : ∀ l : Fin D_LAYERS,
        let w := wotsLeafOfPos l pos
        (evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c
          (ω.v.nv (honestMsgSite w))) (decodeWots l.val) (htMaxCtr l.val) 0)).isSome := by
      intro l; dsimp only; rw [hwSearch l]
      fin_cases l
      · change (firstSome (decodeWots 0) (htSearchCap M_WOTS 0) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos)))).isSome = true; rw [hw0]; rfl
      · change (firstSome (decodeWots 1) (htSearchCap M_WOTS 1) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos)))).isSome = true; rw [hw1]; rfl
      · change (firstSome (decodeWots 2) (htSearchCap M_WOTS 2) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos)))).isSome = true; rw [hw2]; rfl
      · change (firstSome (decodeWots 3) (htSearchCap M_WOTS 3) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos)))).isSome = true; rw [hw3]; rfl
    have h4 := eval_signHtLoop_isSome_of_honest hag pos accNodes hall
    rw [hht] at h4; cases h4

attribute [local irreducible] bgsSignFtsM signHtLoop

private theorem eval_signIdeal_isSome_of_honest {h : Hash} {sk : SecretKey} {v : CircuitVals}
    (hag : AgreesOnCircuit h (skSeedOf sk) v) (msg : Message)
    (ctrFts : Nat) (gd : GoodDigest)
    (hFts : evalWithAnswerFn h
      (searchLoop (fun c => wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg)
        decodeHMsg M_FTS 0) = some (ctrFts, gd))
    (hWots : ∀ l : Fin D_LAYERS,
      let w := wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩
      (evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
        (decodeWots l.val) (htMaxCtr l.val) 0)).isSome) :
    (evalWithAnswerFn h (signIdeal (sk, msg))).isSome := by
  unfold signIdeal; dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind, hFts]
  dsimp only
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  rw [evalWithAnswerFn_bind, eval_bgsSignFtsM_honest hag gd]
  dsimp only
  rw [evalWithAnswerFn_bind]
  obtain ⟨⟨allNodes, ctrsHt⟩, hhtSome⟩ :=
    Option.isSome_iff_exists.mp (eval_signHtLoop_isSome_of_honest hag pos (canonicalBgsFtsNodes v gd) hWots)
  rw [hhtSome]; dsimp only
  rw [evalWithAnswerFn_pure]; rfl

theorem eval_signIdeal_fullOverlay (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message) :
    evalWithAnswerFn (fullOverlay base ω) (signIdeal (ω.sk, msg)) = signFromSecrets ω msg := by
  have hag : AgreesOnCircuit (fullOverlay base ω) (skSeedOf ω.sk) ω.v := fullOverlay_agrees base ω
  have hr : ((fullOverlay base ω) (wirePrfMsg (skPrfOf ω.sk) msg)).extractLsb' 0 128 = ω.rLo msg := by
    rw [fullOverlay_wirePrfMsg, extractLo_combinePrfAns]
  have hfts : evalWithAnswerFn (fullOverlay base ω)
      (searchLoop (fun c => wireHMsg c (ω.rLo msg) msg) decodeHMsg M_FTS 0) =
      firstSome decodeHMsg M_FTS (ω.ftsRaw msg) := by
    have hev := eval_searchLoop_eq_firstSome (fullOverlay base ω)
      (fun c => wireHMsg c (ω.rLo msg) msg) decodeHMsg M_FTS 0 (ω.ftsRaw msg)
      (fun c hc => by
        rw [Nat.zero_add]
        exact fullOverlay_wireHMsg M_FTS_lt_pow32 base ω msg c hc)
    rw [hev]
    generalize firstSome decodeHMsg M_FTS (ω.ftsRaw msg) = o
    cases o with
    | none => rfl
    | some p => simp only [Option.map_eq_map, Option.map_some, Nat.zero_add]
  have hwAll : ∀ (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS),
      let w := wotsLeafOfPos l pos
      evalWithAnswerFn (fullOverlay base ω)
        (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (ω.v.nv (honestMsgSite w)))
          (decodeWots l.val) (htMaxCtr l.val) 0) =
        firstSome (decodeWots l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) (ω.wotsRaw w)) := by
    intro pos l; dsimp only
    let k := htSearchCap M_WOTS l.val
    have hkEq : htMaxCtr l.val = k := (htSearchCap_M_WOTS l.val l.isLt).symm
    have hev := eval_searchLoop_eq_firstSome (fullOverlay base ω)
      (fun c => wireHWots l.val (wotsLeafOfPos l pos).tree.val (wotsLeafOfPos l pos).leaf.val c
        (ω.v.nv (honestMsgSite (wotsLeafOfPos l pos))))
      (decodeWots l.val) k 0 (vecPrefix k (htSearchCap_le M_WOTS l.val) (ω.wotsRaw (wotsLeafOfPos l pos)))
      (fun c hc => by
        rw [Nat.zero_add]
        exact fullOverlay_wireHWots M_WOTS_le_pow24 base ω (wotsLeafOfPos l pos) c hc)
    rw [hkEq, hev]
    cases firstSome (decodeWots l.val) k (vecPrefix k (htSearchCap_le M_WOTS l.val) (ω.wotsRaw (wotsLeafOfPos l pos))) <;> simp
  generalize hh : fullOverlay base ω = h at hag hr hfts hwAll ⊢
  cases hsg : evalWithAnswerFn h (signIdeal (ω.sk, msg)) with
  | some sig =>
    obtain ⟨ctrFts, gd, ctrs, cws, hF, hS, hEqSig⟩ := eval_signIdeal_honest hag hsg
    rw [hr] at hF hEqSig
    have hF' : firstSome decodeHMsg M_FTS (ω.ftsRaw msg) = some (ctrFts, gd) := hfts.symm.trans hF
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    have hS' : ∀ l : Fin D_LAYERS,
        firstSome (decodeWots l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) (ω.wotsRaw (wotsLeafOfPos l pos))) =
          some (ctrs l, cws l) :=
      fun l => (hwAll pos l).symm.trans (hS l)
    unfold signFromSecrets
    rw [hF']; dsimp only
    rw [hS' ⟨0, by decide⟩, hS' ⟨1, by decide⟩, hS' ⟨2, by decide⟩, hS' ⟨3, by decide⟩]
    dsimp only
    have hctrsEq : ![ctrs ⟨0, by decide⟩, ctrs ⟨1, by decide⟩, ctrs ⟨2, by decide⟩, ctrs ⟨3, by decide⟩] = ctrs := by
      funext l; fin_cases l <;> rfl
    have hcwsEq : ![cws ⟨0, by decide⟩, cws ⟨1, by decide⟩, cws ⟨2, by decide⟩, cws ⟨3, by decide⟩] = cws := by
      funext l; fin_cases l <;> rfl
    rw [hctrsEq, hcwsEq, hEqSig]
  | none =>
    unfold signFromSecrets
    by_contra hne
    generalize hf0 : firstSome decodeHMsg M_FTS (ω.ftsRaw msg) = oFts at hne
    rcases oFts with _ | ⟨ctrFts, gd⟩
    · exact hne rfl
    · dsimp only at hne
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      generalize hw0 : firstSome (decodeWots 0) (htSearchCap M_WOTS 0)
        (vecPrefix (htSearchCap M_WOTS 0) (htSearchCap_le M_WOTS 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos))) = o0 at hne
      generalize hw1 : firstSome (decodeWots 1) (htSearchCap M_WOTS 1)
        (vecPrefix (htSearchCap M_WOTS 1) (htSearchCap_le M_WOTS 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos))) = o1 at hne
      generalize hw2 : firstSome (decodeWots 2) (htSearchCap M_WOTS 2)
        (vecPrefix (htSearchCap M_WOTS 2) (htSearchCap_le M_WOTS 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos))) = o2 at hne
      generalize hw3 : firstSome (decodeWots 3) (htSearchCap M_WOTS 3)
        (vecPrefix (htSearchCap M_WOTS 3) (htSearchCap_le M_WOTS 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos))) = o3 at hne
      rcases o0 with _ | ⟨c0, cw0⟩; · exact hne rfl
      rcases o1 with _ | ⟨c1, cw1⟩; · exact hne rfl
      rcases o2 with _ | ⟨c2, cw2⟩; · exact hne rfl
      rcases o3 with _ | ⟨c3, cw3⟩; · exact hne rfl
      have hFtsSome : evalWithAnswerFn h
          (searchLoop (fun c => wireHMsg c ((h (wirePrfMsg (skPrfOf ω.sk) msg)).extractLsb' 0 128) msg)
            decodeHMsg M_FTS 0) = some (ctrFts, gd) := by
        rw [hr, hfts, hf0]
      have hall : ∀ l : Fin D_LAYERS,
          let w := wotsLeafOfPos l pos
          (evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c
            (ω.v.nv (honestMsgSite w))) (decodeWots l.val) (htMaxCtr l.val) 0)).isSome := by
        intro l; dsimp only; rw [hwAll pos l]
        fin_cases l
        · change (firstSome (decodeWots 0) (htSearchCap M_WOTS 0) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos)))).isSome = true; rw [hw0]; rfl
        · change (firstSome (decodeWots 1) (htSearchCap M_WOTS 1) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos)))).isSome = true; rw [hw1]; rfl
        · change (firstSome (decodeWots 2) (htSearchCap M_WOTS 2) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos)))).isSome = true; rw [hw2]; rfl
        · change (firstSome (decodeWots 3) (htSearchCap M_WOTS 3) (vecPrefix _ _ (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos)))).isSome = true; rw [hw3]; rfl
      have hSome := eval_signIdeal_isSome_of_honest hag msg ctrFts gd hFtsSome hall
      rw [hsg] at hSome; cases hSome

/-! ### 5. Detached Game, Pointwise Identical-Until-Bad, and Blind Lazy-to-Eager Coupling -/

attribute [local irreducible] keygenIdeal signIdeal verifyIdeal footprint tableDraw extend

/-! #### 5a. Universal Finite Domain `allDomain` and `trimmed_eq_realOnSecrets` -/

private theorem finite_seed : Finite Seed := by
  let enc : Seed → Fin 2 × Fin BGS_R × Fin (2 ^ H_TOTAL) × Fin 1024 × Fin BGS_T := fun s =>
    match s with
    | .bgs pos layer owner leaf =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        (0, layer, pos, ⟨owner.val, hown⟩, leaf)
    | .ht l tr lf ci =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
        have hci : ci.val < BGS_T := lt_trans (lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)) (by decide)
        (1, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, ⟨ci.val, hci⟩)
  refine Finite.of_injective enc ?_
  intro a b h
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq] at h
  · rcases h with ⟨_, rfl, rfl, hown, rfl⟩
    congr 1; exact Fin.ext (Fin.mk.inj hown)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · rcases h with ⟨_, hl, htr, hlf, hci⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    congr 1
    · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hci)

private theorem finite_site : Finite Site := by
  let enc : Site → Fin 8 × Fin BGS_R × Fin (2 ^ H_TOTAL) × Fin 1024 × Fin 1024 × Fin 64 × Fin 80 := fun s =>
    match s with
    | .bgsLeafChain pos layer owner leaf step =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hlf : leaf.val < 1024 := lt_trans leaf.isLt (by decide)
        have hst : step.val < 80 := lt_trans step.isLt (by decide)
        (0, layer, pos, ⟨owner.val, hown⟩, ⟨leaf.val, hlf⟩, 0, ⟨step.val, hst⟩)
    | .bgsLeaf pos layer owner leaf =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hlf : leaf.val < 1024 := lt_trans leaf.isLt (by decide)
        (1, layer, pos, ⟨owner.val, hown⟩, ⟨leaf.val, hlf⟩, 0, 0)
    | .bgsEdgeChain pos layer owner depth nodeIdx step =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hni : nodeIdx.val < 1024 :=
          lt_of_lt_of_le nodeIdx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show depth.val + 1 ≤ 10 by have := depth.isLt; unfold BGS_L at *; omega)) (by decide))
        have hd : depth.val < 64 := lt_trans depth.isLt (by decide)
        have hst : step.val < 80 := lt_trans (lt_of_lt_of_le step.isLt (Codebook.bgsCap_le_five depth.val)) (by decide)
        (2, layer, pos, ⟨owner.val, hown⟩, ⟨nodeIdx.val, hni⟩, ⟨depth.val, hd⟩, ⟨step.val, hst⟩)
    | .bgsNode pos layer owner depth nodeIdx =>
        have hown : owner.val < 1024 := lt_trans owner.isLt (by decide)
        have hni : nodeIdx.val < 1024 :=
          lt_of_lt_of_le nodeIdx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show depth.val ≤ 10 by have := depth.isLt; unfold BGS_L at *; omega)) (by decide))
        have hd : depth.val < 64 := lt_trans depth.isLt (by decide)
        (3, layer, pos, ⟨owner.val, hown⟩, ⟨nodeIdx.val, hni⟩, ⟨depth.val, hd⟩, 0)
    | .bgsMerkle pos h idx =>
        have hh : h.val < BGS_R := lt_trans h.isLt (by decide)
        have hidx : idx.val < 1024 :=
          lt_of_lt_of_le idx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show BGS_U - 1 - h.val ≤ 10 by unfold BGS_U at *; omega)) (by decide))
        (4, ⟨h.val, hh⟩, pos, ⟨idx.val, hidx⟩, 0, 0, 0)
    | .htF l tr lf ci step =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
        have hci : ci.val < 1024 := lt_trans (lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)) (by decide)
        have hst : step.val < 80 := lt_of_lt_of_le step.isLt (le_trans (htW_sub_one_le_79 l.val) (by decide))
        (5, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, ⟨ci.val, hci⟩, 0, ⟨step.val, hst⟩)
    | .htLeaf l tr lf =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
        (6, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, 0, 0, 0)
    | .htH l tr h idx =>
        have hl : l.val < BGS_R := lt_trans l.isLt (by decide)
        have htr : tr.val < 2 ^ H_TOTAL :=
          lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
        have hidx : idx.val < 1024 :=
          lt_of_lt_of_le idx.isLt (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show htHeight l.val - 1 - h.val ≤ 10 by have := htHeight_le_ten l.val; omega))
        have hh : h.val < 64 := lt_trans h.isLt (lt_of_le_of_lt (htHeight_le_ten l.val) (by decide))
        (7, ⟨l.val, hl⟩, ⟨tr.val, htr⟩, ⟨idx.val, hidx⟩, 0, ⟨h.val, hh⟩, 0)
  refine Finite.of_injective enc ?_
  intro a b h
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq] at h
  all_goals try exact absurd h.1 (by decide)
  · rcases h with ⟨_, rfl, rfl, hown, hlf, _, hst⟩
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, rfl, rfl, hown, hlf, _, _⟩
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hlf)
  · rcases h with ⟨_, rfl, rfl, hown, hni, hd, hst⟩
    have hdEq : _ = _ := Fin.ext (Fin.mk.inj hd)
    subst hdEq
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hni)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, rfl, rfl, hown, hni, hd, _⟩
    have hdEq : _ = _ := Fin.ext (Fin.mk.inj hd)
    subst hdEq
    congr 1; · exact Fin.ext (Fin.mk.inj hown)
    · exact Fin.ext (Fin.mk.inj hni)
  · rcases h with ⟨_, hh, rfl, hidx, _, _, _⟩
    have hhEq : _ = _ := Fin.ext (Fin.mk.inj hh)
    subst hhEq
    congr 1; exact Fin.ext (Fin.mk.inj hidx)
  · rcases h with ⟨_, hl, htr, hlf, hci, _, hst⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    congr 1; · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hci)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, hl, htr, hlf, _, _, _⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    congr 1; · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
  · rcases h with ⟨_, hl, htr, hidx, _, hh, _⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    have htrEq : _ = _ := Fin.ext (Fin.mk.inj htr)
    have hhEq : _ = _ := Fin.ext (Fin.mk.inj hh)
    subst htrEq; subst hhEq
    congr 1; exact Fin.ext (Fin.mk.inj hidx)

private theorem finite_wotsLeaf : Finite WotsLeaf := by
  let enc : WotsLeaf → Fin D_LAYERS × Fin (2 ^ 27) × Fin 1024 := fun w =>
    have htr : w.tree.val < 2 ^ 27 :=
      lt_of_lt_of_le w.tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (htTreeBits_le_27 w.l.val))
    have hlf : w.leaf.val < 1024 :=
      lt_of_lt_of_le w.leaf.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten w.l.val))
    (w.l, ⟨w.tree.val, htr⟩, ⟨w.leaf.val, hlf⟩)
  refine Finite.of_injective enc ?_
  intro a b h
  rcases a with ⟨la, ta, lfa⟩; rcases b with ⟨lb, tb, lfb⟩
  simp only [enc, Prod.mk.injEq] at h
  rcases h with ⟨rfl, htr, hlf⟩
  congr 1
  · exact Fin.ext (Fin.mk.inj htr)
  · exact Fin.ext (Fin.mk.inj hlf)

/-- Noncomputable finite set of all elements of a `Finite` type (never evaluated by kernel). -/
noncomputable def finsetUniv (α : Type) [Finite α] : Finset α :=
  (Set.finite_univ : (Set.univ : Set α).Finite).toFinset

private theorem mem_finsetUniv {α : Type} [Finite α] (x : α) : x ∈ finsetUniv α := by
  simp [finsetUniv]

/-- All queries reachable by `adv` across all coin/hash/sign responses within budget `rem`. -/
noncomputable def interactFootprint {α : Type} :
    OracleComp (World + SigningSpec bgs4Sizes) α → Nat → Finset Query :=
  OracleComp.construct
    (fun _ _ => ∅)
    (fun q _ tails rem =>
      match q with
      | .inl (.inl coin) => (finsetUniv (unifSpec.Range coin)).biUnion (fun x => tails x rem)
      | .inl (.inr hq) =>
          if rem = 0 then ∅
          else insert hq ((finsetUniv (BitVec 256)).biUnion (fun ans => tails ans (rem - 1)))
      | .inr _ =>
          if rem = 0 then ∅
          else (finsetUniv (Option (Bytes S_BYTES))).biUnion (fun osig => tails osig (rem - 1)))

/-- All queries reachable by `cut (fun _ => 1) (verifyIdeal (msg, pk, sig)) rem` across all `(msg, sig)`. -/
noncomputable def verifyFootprint (pk : PublicKey) (rem : Nat) : Finset Query :=
  (finsetUniv Message).biUnion fun msg =>
    (finsetUniv (Bytes S_BYTES)).biUnion fun sig =>
      footprint (liftM (cut (fun _ => 1) (verifyIdeal (msg, pk, sig)) rem) : OracleComp World _)

/-- Universal finite query domain covering `gameTrimmed`, `detachedGame`, and every `Seed`,
    `Site`, `WotsLeaf`, and `Message`. -/
noncomputable def allDomain (Q : Nat) (adv : Adversary bgs4Sizes) : Finset Query :=
  footprint (gameTrimmed idealProgram Q adv) ∪
    ((finsetUniv PublicKey).biUnion fun pk => interactFootprint (adv pk) Q ∪ verifyFootprint pk Q) ∪
    ((@finsetUniv Site finite_site).image fun s => siteQuery s (List.replicate (parents s).length 0)) ∪
    ((@finsetUniv Seed finite_seed).image fun s => seedPrfQuery 0 s) ∪
    ((@finsetUniv WotsLeaf finite_wotsLeaf).image fun w => wireHWots w.l.val w.tree.val w.leaf.val 0 0) ∪
    ((finsetUniv Message).image fun m => wireHMsg 0 0 m)

private theorem footprint_gameTrimmed_subset_allDomain (Q : Nat) (adv : Adversary bgs4Sizes) :
    footprint (gameTrimmed idealProgram Q adv) ⊆ allDomain Q adv := by
  unfold allDomain
  intro q hq
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))

private theorem interactFootprint_subset_allDomain (Q : Nat) (adv : Adversary bgs4Sizes) (pk : PublicKey) :
    interactFootprint (adv pk) Q ⊆ allDomain Q adv := by
  unfold allDomain
  intro q hq
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨pk, mem_finsetUniv pk, Or.inl hq⟩))))

private theorem verifyFootprint_subset_allDomain (Q : Nat) (adv : Adversary bgs4Sizes) (pk : PublicKey) :
    verifyFootprint pk Q ⊆ allDomain Q adv := by
  unfold allDomain
  intro q hq
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨pk, mem_finsetUniv pk, Or.inr hq⟩))))

private theorem mem_listSite_allDomain (Q : Nat) (adv : Adversary bgs4Sizes) (s : Site) :
    s ∈ listSite (allDomain Q adv) := by
  rw [mem_listSite]
  have hqMem : siteQuery s (List.replicate (parents s).length 0) ∈ allDomain Q adv := by
    unfold allDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, @mem_finsetUniv Site finite_site s, rfl⟩)))
  exact mem_domSite_of_frame hqMem (frame_siteQuery s _ (List.length_replicate))

private theorem mem_listSeed_allDomain (Q : Nat) (adv : Adversary bgs4Sizes) (sd : Seed) :
    sd ∈ listSeed (allDomain Q adv) := by
  rw [mem_listSeed]
  have hqMem : seedPrfQuery 0 sd ∈ allDomain Q adv := by
    unfold allDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inr ⟨sd, @mem_finsetUniv Seed finite_seed sd, rfl⟩))
  unfold domSeed
  rw [Finset.mem_union]
  left
  rw [Finset.mem_biUnion]
  refine ⟨seedPrfQuery 0 sd, hqMem, ?_⟩
  rw [List.mem_toFinset]
  cases sd with
  | bgs pos layer owner leaf =>
    have hlf64 : leaf.val < BGS_T := leaf.isLt
    have hprf := prfFrame_wireBgsPrf 0 pos layer owner ⟨leaf.val / 2, by unfold BGS_T at *; omega⟩
    have hqEq : seedPrfQuery 0 (.bgs pos layer owner leaf) =
        wireBgsPrf pos.val 0 layer.val owner.val (leaf.val / 2) 0 := rfl
    rw [hqEq]
    have hm := prfSeedsOfQuery_mem_of_prfFrame hprf
    by_cases hev : leaf.val % 2 = 0
    · have hc : (⟨2 * (leaf.val / 2), by unfold BGS_T at *; omega⟩ : Fin BGS_T) = leaf := Fin.ext (by dsimp only; omega)
      simpa [hc] using hm.1
    · have hc : (⟨2 * (leaf.val / 2) + 1, by unfold BGS_T at *; omega⟩ : Fin BGS_T) = leaf := Fin.ext (by dsimp only; omega)
      have h2 := hm.2 (.bgs pos layer owner ⟨2 * (leaf.val / 2) + 1, by unfold BGS_T at *; omega⟩) rfl
      simpa [hc] using h2
  | ht l tr lf ci =>
    have hp : ci.val / 2 < (htL l.val + 1) / 2 := by have := ci.isLt; omega
    have hprf := prfFrame_wirePrfHt 0 l tr lf ⟨ci.val / 2, hp⟩
    have hqEq : seedPrfQuery 0 (.ht l tr lf ci) = wirePrfHt l.val tr.val lf.val (ci.val / 2) 0 := rfl
    rw [hqEq]
    have hm := prfSeedsOfQuery_mem_of_prfFrame hprf
    by_cases hev : ci.val % 2 = 0
    · have hc : (⟨2 * (ci.val / 2), by have := ci.isLt; omega⟩ : Fin (htL l.val)) = ci := Fin.ext (by dsimp only; omega)
      simpa [hc] using hm.1
    · have h1 : 2 * (ci.val / 2) + 1 < htL l.val := by have := ci.isLt; omega
      have hc : (⟨2 * (ci.val / 2) + 1, h1⟩ : Fin (htL l.val)) = ci := Fin.ext (by dsimp only; omega)
      have h2 := hm.2 (.ht l tr lf ⟨2 * (ci.val / 2) + 1, h1⟩) (by simp [h1])
      simpa [hc] using h2

private theorem mem_listWots_allDomain (Q : Nat) (adv : Adversary bgs4Sizes) (w : WotsLeaf) :
    w ∈ listWots (allDomain Q adv) := by
  rw [mem_listWots]
  have hqMem : wireHWots w.l.val w.tree.val w.leaf.val 0 0 ∈ allDomain Q adv := by
    unfold allDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨w, @mem_finsetUniv WotsLeaf finite_wotsLeaf w, rfl⟩)
  exact mem_domWots_of_wotsFrame hqMem (wotsFrame_wireHWots w 0 0)

private theorem mem_listMsg_allDomain (Q : Nat) (adv : Adversary bgs4Sizes) (m : Message) :
    m ∈ listMsg (allDomain Q adv) := by
  rw [mem_listMsg]
  have hqMem : wireHMsg 0 0 m ∈ allDomain Q adv := by
    unfold allDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨m, mem_finsetUniv m, rfl⟩
  exact mem_domMsg_of_hMsgFrame hqMem (hMsgFrame_wireHMsg 0 0 m)

private theorem footprint_bind_subset {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (x : α) (hx : x ∈ support p) :
    footprint (k x) ⊆ footprint (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp only [pure_bind]; exact Finset.Subset.refl _
  | query_bind q f ih =>
    rw [mem_support_bind_iff] at hx
    rcases hx with ⟨v, _, hv⟩
    rw [bind_assoc]
    intro r hr
    cases q with
    | inl coin => exact (mem_footprint_query_inl coin _ r).mpr ⟨v, ih v hv hr⟩
    | inr hq => exact (mem_footprint_query_inr hq _ r).mpr (Or.inr ⟨v, ih v hv hr⟩)

private theorem simulateQ_fixed_congr_on_footprint {α : Type} {h1 h2 : Hash}
    (p : OracleComp World α) (hag : ∀ q ∈ footprint p, h1 q = h2 q) :
    simulateQ (fixed h1) p = simulateQ (fixed h2) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
    cases q with
    | inl coin =>
      change (query (spec := unifSpec) coin >>= fun v => simulateQ (fixed h1) (k v)) =
        (query (spec := unifSpec) coin >>= fun v => simulateQ (fixed h2) (k v))
      congr 1; funext v
      exact ih v (fun r hr => hag r ((mem_footprint_query_inl coin k r).mpr ⟨v, hr⟩))
    | inr hq =>
      have heq : h1 hq = h2 hq := hag hq ((mem_footprint_query_inr hq k hq).mpr (Or.inl rfl))
      change (pure (h1 hq) >>= fun v => simulateQ (fixed h1) (k v)) =
        (pure (h2 hq) >>= fun v => simulateQ (fixed h2) (k v))
      simp only [pure_bind, ← heq]
      exact ih (h1 hq) (fun r hr => hag r ((mem_footprint_query_inr hq k r).mpr (Or.inr ⟨h1 hq, hr⟩)))

private theorem simulateQ_fixed_liftProb {α : Type} (h : Hash) (p : ProbComp α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind coin k ih =>
    change simulateQ (fixed h) ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => liftM (k x)) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change (query (spec := unifSpec) coin >>= fun x => simulateQ (fixed h) (liftM (k x) : OracleComp World α)) = _
    simp_rw [ih]; rfl

private theorem mem_support_liftProb {α : Type} (p : ProbComp α) {x : α} (hx : x ∈ support p) :
    x ∈ support (liftM p : OracleComp World α) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hx
  | query_bind coin k ih =>
    rw [mem_support_bind_iff] at hx
    rcases hx with ⟨v, hv, hkv⟩
    change x ∈ support ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun u => liftM (k u))
    rw [mem_support_bind_iff]
    exact ⟨v, by simp, ih v hkv⟩

private theorem evalSPMF_bind_congr_support {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x ∈ support mx, 𝒮[f x] = 𝒮[g x]) :
    𝒮[mx >>= f] = 𝒮[mx >>= g] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply tsum_congr; intro x
  by_cases hx : x ∈ support mx
  · congr 1
    rw [← probOutput_evalSPMF, h x hx, probOutput_evalSPMF]
  · have hz : Pr[= x | mx] = 0 := probOutput_eq_zero mx x hx
    rw [hz, zero_mul, zero_mul]

private theorem sampleFullSecretsForSk_sk_eq {mFts mWots : Nat} (D : Finset Query) (sk : SecretKey)
    {ω : FullSecrets mFts mWots} (hω : ω ∈ support (sampleFullSecretsForSk mFts mWots D sk)) :
    ω.sk = sk := by
  unfold sampleFullSecretsForSk at hω
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hω
  rcases hω with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  rfl

/-- Step 5a: Replace the shared lazy random oracle on `gameTrimmed` with eager
    `ω ← sampleFullSecrets M_FTS M_WOTS (allDomain Q adv)` and `g ← tableDraw (allDomain Q adv)`
    combined via `fullOverlay`. -/
theorem trimmed_eq_realOnSecrets (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] =
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
        tableDraw (allDomain Q adv) >>= fun g =>
        simulateQ (fixed (fullOverlay (extend (allDomain Q adv) ∅ g) ω))
          (gameTrimmedWithSk idealProgram Q adv ω.sk)] := by
  set D := allDomain Q adv
  rw [← probOutput_evalSPMF, shared_eager (gameTrimmed idealProgram Q adv) D
      (footprint_gameTrimmed_subset_allDomain Q adv) ∅]
  have hStep1 :
      𝒮[tableDraw D >>= fun g => simulateQ (fixed (extend D ∅ g)) (gameTrimmed idealProgram Q adv)] =
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk idealProgram Q adv sk)] := by
    have hgm : ∀ g : D → BitVec 256,
        simulateQ (fixed (extend D ∅ g)) (gameTrimmed idealProgram Q adv) =
        (($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
          simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk idealProgram Q adv sk)) := by
      intro g
      unfold gameTrimmed
      rw [simulateQ_bind, simulateQ_fixed_liftProb]
    simp_rw [hgm]
    exact evalSPMF_bind_bind_swap _ _ _
  rw [hStep1]
  have hStep2 :
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk idealProgram Q adv sk)] =
      𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω => tableDraw D >>= fun g =>
        simulateQ (fixed (fullOverlay (extend D ∅ g) ω)) (gameTrimmedWithSk idealProgram Q adv ω.sk)] := by
    unfold sampleFullSecrets
    simp only [bind_assoc]
    apply evalSPMF_bind_congr' _; intro sk
    rw [← fullOverlay_law M_FTS_lt_pow32 M_WOTS_le_pow24 D sk
      (fun t => simulateQ (fixed (extend D ∅ t)) (gameTrimmedWithSk idealProgram Q adv sk))]
    apply evalSPMF_bind_congr_support; intro ω hω
    have hskEq : ω.sk = sk := sampleFullSecretsForSk_sk_eq D sk hω
    rw [hskEq]
    apply evalSPMF_bind_congr' _; intro g
    have hfpSub : footprint (gameTrimmedWithSk idealProgram Q adv sk) ⊆ D := by
      have hskMem : sk ∈ support (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) :=
        mem_support_liftProb ($ᵗ SecretKey) (by simp)
      have hsub1 : footprint (gameTrimmedWithSk idealProgram Q adv sk) ⊆
          footprint (gameTrimmed idealProgram Q adv) :=
        footprint_bind_subset (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey)
          (gameTrimmedWithSk idealProgram Q adv) sk hskMem
      exact hsub1.trans (footprint_gameTrimmed_subset_allDomain Q adv)
    have hsimEq :
        simulateQ (fixed (extend D ∅ (fun q : D => fullOverlay (extend D ∅ g) ω q.val)))
          (gameTrimmedWithSk idealProgram Q adv sk) =
        simulateQ (fixed (fullOverlay (extend D ∅ g) ω))
          (gameTrimmedWithSk idealProgram Q adv sk) := by
      apply simulateQ_fixed_congr_on_footprint
      intro q hq
      have hqD : q ∈ D := hfpSub hq
      simp [extend, hqD]
    rw [hsimEq]
  rw [hStep2, probOutput_evalSPMF]

/-! #### 5b. Detached Game, Pointwise Identical-Until-Bad, and Re-Lazification -/

/-- Find the first index `i` (offset from `k`) whose label in `ps` is NOT yet disclosed. -/
noncomputable def firstUndisclosedIdx (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) :
    Nat → List Label → Option (Nat × Label)
  | _, [] => none
  | k, u :: us =>
      letI := Classical.propDecidable
      if Disclosed sd sw u then firstUndisclosedIdx sd sw (k + 1) us
      else some (k, u)

theorem firstUndisclosedIdx_eq_none_iff (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (ps : List Label) :
    ∀ k, firstUndisclosedIdx sd sw k ps = none ↔ ∀ u ∈ ps, Disclosed sd sw u := by
  induction ps with
  | nil => intro k; simp [firstUndisclosedIdx]
  | cons u us ih =>
    intro k
    unfold firstUndisclosedIdx
    by_cases hd : Disclosed sd sw u
    · rw [if_pos hd, ih (k + 1)]
      simp [hd]
    · rw [if_neg hd]
      simp [hd]

theorem firstUndisclosedIdx_eq_some (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (ps : List Label) :
    ∀ k i u, firstUndisclosedIdx sd sw k ps = some (i, u) →
      k ≤ i ∧ i - k < ps.length ∧ ps[i - k]? = some u ∧ u ∈ ps ∧ ¬ Disclosed sd sw u := by
  induction ps with
  | nil => intro k i u h; cases h
  | cons v vs ih =>
    intro k i u h
    unfold firstUndisclosedIdx at h
    by_cases hd : Disclosed sd sw v
    · rw [if_pos hd] at h
      obtain ⟨hki, hlt, hget, hmem, hnd⟩ := ih (k + 1) i u h
      have hsub : i - k = (i - (k + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_, List.mem_cons_of_mem v hmem, hnd⟩
      rw [hsub]; simpa using hget
    · rw [if_neg hd] at h
      injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      simp [hd]

/-- Update the WOTS signed-leaf map on all `4` layers along global position `pos`. -/
def updateSw4 (sw : WotsLeaf → Option (Nat × WotsDigits)) (pos : Fin (2 ^ H_TOTAL))
    (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) : WotsLeaf → Option (Nat × WotsDigits) :=
  fun w => if w = wotsLeafOfPos w.l pos then some (ctrs w.l, cws w.l) else sw w

private theorem updateSw4_apply_layer (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) (l : Fin D_LAYERS) :
    updateSw4 sw pos ctrs cws (wotsLeafOfPos l pos) = some (ctrs l, cws l) := by
  unfold updateSw4
  have hl : (wotsLeafOfPos l pos).l = l := rfl
  simp [hl]

private theorem updateSw4_apply_of_ne (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) {w : WotsLeaf}
    (hne : ∀ l : Fin D_LAYERS, w ≠ wotsLeafOfPos l pos) :
    updateSw4 sw pos ctrs cws w = sw w := by
  unfold updateSw4
  rw [if_neg (hne w.l)]

private theorem updateSw4_mono_some {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {pos : Fin (2 ^ H_TOTAL)} {ctrs : Fin D_LAYERS → Nat} {cws : Fin D_LAYERS → WotsDigits}
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l pos) = some p → p = (ctrs l, cws l))
    {w : WotsLeaf} {p : Nat × WotsDigits} (hw : sw w = some p) :
    updateSw4 sw pos ctrs cws w = some p := by
  by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
  · rcases hex with ⟨l, rfl⟩
    rw [updateSw4_apply_layer, hagree l p hw]
  · push Not at hex
    rw [updateSw4_apply_of_ne _ _ _ _ hex, hw]

private theorem signedConsistent_empty : SignedConsistent [] (fun _ => none) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

private theorem signedConsistent_updateSw4 {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits)
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some p → p = (ctrs l, cws l))
    (hval : ∀ l : Fin D_LAYERS, wotsValid l.val (cws l)) :
    SignedConsistent (gd :: sd) (updateSw4 sw ⟨gd.pos.toNat, gd.pos.isLt⟩ ctrs cws) := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro gd' hmem l
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [updateSw4_apply_layer]; rfl
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hcons.ofDigest gd' hrest l)
      rw [updateSw4_mono_some hagree hp]; rfl
  · intro w hw
    by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
    · rcases hex with ⟨l, rfl⟩
      exact ⟨gd, List.mem_cons_self, rfl⟩
    · push Not at hex
      rw [updateSw4_apply_of_ne _ _ _ _ hex] at hw
      obtain ⟨gd', hm', heq'⟩ := hcons.toDigest w hw
      exact ⟨gd', List.mem_cons_of_mem gd hm', heq'⟩
  · intro w ctr0 cw0 hw
    by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
    · rcases hex with ⟨l, rfl⟩
      have hu := updateSw4_apply_layer sw pos ctrs cws l
      rw [hu] at hw
      have hcw : cws l = cw0 := (Prod.mk.inj (Option.some.inj hw)).2
      rw [← hcw]; exact hval l
    · push Not at hex
      rw [updateSw4_apply_of_ne _ _ _ _ hex] at hw
      exact hcons.validWots w ctr0 cw0 hw

private theorem disclosed_mono {sd1 sd2 : List GoodDigest}
    {sw1 sw2 : WotsLeaf → Option (Nat × WotsDigits)}
    (hsd : ∀ gd ∈ sd1, gd ∈ sd2)
    (hsw : ∀ w p, sw1 w = some p → sw2 w = some p)
    {u : Label} (hu : Disclosed sd1 sw1 u) : Disclosed sd2 sw2 u := by
  cases u with
  | inl sd =>
    cases sd with
    | bgs pos layer owner leaf =>
      rcases hu with ⟨gd, hm, h1, h2, h3, h4⟩
      exact ⟨gd, hsd gd hm, h1, h2, h3, h4⟩
    | ht l tr lf ci =>
      rcases hu with ⟨ctr, cw, hw, h1⟩
      exact ⟨ctr, cw, hsw _ _ hw, h1⟩
  | inr s =>
    cases s with
    | bgsLeafChain pos layer owner leaf step =>
      rcases hu with ⟨gd, hm, h1, h2, h3, h4⟩
      exact ⟨gd, hsd gd hm, h1, h2, h3, h4⟩
    | bgsLeaf pos layer owner leaf =>
      rcases hu with ⟨gd, hm, h1, h2, h3⟩
      exact ⟨gd, hsd gd hm, h1, h2, h3⟩
    | bgsEdgeChain pos layer owner depth nodeIdx step =>
      rcases hu with ⟨gd, hm, h1, h2, h3⟩
      exact ⟨gd, hsd gd hm, h1, h2, h3⟩
    | bgsNode pos layer owner depth nodeIdx =>
      rcases hu with ⟨gd, hm, h1, h2⟩
      exact ⟨gd, hsd gd hm, h1, h2⟩
    | bgsMerkle pos h idx =>
      rcases hu with ⟨gd, hm, h1, h2⟩
      exact ⟨gd, hsd gd hm, h1, h2⟩
    | htF l tr lf ci st =>
      rcases hu with ⟨ctr, cw, hw, h1⟩
      exact ⟨ctr, cw, hsw _ _ hw, h1⟩
    | htLeaf l tr lf =>
      rcases hu with ⟨lf', h1, h2⟩
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h1
      exact ⟨lf', by rw [hsw _ _ hp]; rfl, h2⟩
    | htH l tr h idx =>
      rcases hu with htop | ⟨lf', h1, h2⟩
      · exact Or.inl htop
      · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h1
        exact Or.inr ⟨lf', by rw [hsw _ _ hp]; rfl, h2⟩

private theorem eval_searchLoop_eq_firstSome_zero {β : Type} (h : Hash) (inputs : Nat → Query)
    (dec : BitVec 256 → Option β) (M : Nat) (raw : Fin M → BitVec 256)
    (hag : ∀ (c : Fin M), inSearchPrefix dec M raw c.val → h (inputs c.val) = raw c) :
    evalWithAnswerFn h (searchLoop inputs dec M 0) = firstSome dec M raw := by
  rw [eval_searchLoop_eq_firstSome h inputs dec M 0 raw (fun c hc => by rw [Nat.zero_add]; exact hag c hc)]
  generalize firstSome dec M raw = o
  cases o with
  | none => rfl
  | some p => simp only [Option.map_eq_map, Option.map_some, Nat.zero_add]

private theorem eval_searchLoop_fts_fullOverlay {mFts mWots : Nat} (hmFts : mFts < 2 ^ 32)
    (base : Hash) (ω : FullSecrets mFts mWots) (msg : Message) :
    evalWithAnswerFn (fullOverlay base ω)
      (searchLoop (fun c => wireHMsg c (ω.rLo msg) msg) decodeHMsg mFts 0) =
    firstSome decodeHMsg mFts (ω.ftsRaw msg) :=
  eval_searchLoop_eq_firstSome_zero (fullOverlay base ω) (fun c => wireHMsg c (ω.rLo msg) msg)
    decodeHMsg mFts (ω.ftsRaw msg) (fun c hc => fullOverlay_wireHMsg hmFts base ω msg c hc)

private theorem eval_searchLoop_wots_fullOverlay {mFts mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (base : Hash) (ω : FullSecrets mFts mWots) (w : WotsLeaf) :
    evalWithAnswerFn (fullOverlay base ω)
      (searchLoop (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (ω.v.nv (honestMsgSite w)))
        (decodeWots w.l.val) (htSearchCap mWots w.l.val) 0) =
    firstSome (decodeWots w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) :=
  eval_searchLoop_eq_firstSome_zero (fullOverlay base ω)
    (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (ω.v.nv (honestMsgSite w)))
    (decodeWots w.l.val) (htSearchCap mWots w.l.val)
    (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w))
    (fun c hc => fullOverlay_wireHWots hmWots base ω w c hc)

private theorem firstSome_eq_of_inSearchPrefix_some {β : Type} (dec : BitVec 256 → Option β)
    (M : Nat) (raw : Fin M → BitVec 256) (c : Nat) (b : β)
    (hpref : inSearchPrefix dec M raw c) (hdec : dec (raw ⟨c, hpref.1⟩) = some b) :
    firstSome dec M raw = some (c, b) := by
  cases hf : firstSome dec M raw with
  | none =>
    exfalso
    have hnone := (firstSome_none_spec dec M raw hf).1 c hpref.1
    rw [hdec] at hnone; cases hnone
  | some p =>
    rcases p with ⟨c0, b0⟩
    obtain ⟨hc0Lt, hdec0, hpre0, _⟩ := firstSome_some_spec dec M raw c0 b0 hf
    have hcEq : c = c0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnone := hpre0 c hlt
        rw [hdec] at hnone; cases hnone
      · have hnone := hpref.2 c0 hgt
        rw [hdec0] at hnone; cases hnone
    subst hcEq
    rw [hdec] at hdec0; injection hdec0 with hb; subst hb; rfl

/-- State carried by the detached game (Section 5b). -/
structure DetState where
  sd : List GoodDigest
  sw : WotsLeaf → Option (Nat × WotsDigits)
  signedMsgs : List Message
  log : SigningLog bgs4Sizes
  seenCase2 : List Query
  badNow : Bool
  tag3Ans : List (BitVec 256)
  tag4Ans : List (WotsLeaf × BitVec 256)

def initDetState : DetState :=
  { sd := [], sw := fun _ => none, signedMsgs := [], log := [],
    seenCase2 := [], badNow := false, tag3Ans := [], tag4Ans := [] }

/-- Allowed (disclosed/signed) Case-1 answer from `ω` given current state `st`. -/
noncomputable def allowedAns {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (q : Query) :
    Option (BitVec 256) := by
  classical
  exact
    match frame q with
    | some (s, xs) =>
        if xs = (parents s).map (labelNode ω.v) ∧ ∀ u ∈ parents s, Disclosed st.sd st.sw u then
          some (combineSiteAns (ω.v.nv s) (ω.v.nh s))
        else none
    | none =>
      match hMsgFrame q with
      | some (c, r, msg) =>
          if h : msg ∈ st.signedMsgs ∧ r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c then
            some (ω.ftsRaw msg ⟨c, h.2.2.1⟩)
          else none
      | none =>
        match wotsFrame q with
        | some (w, c, nd) =>
            if h : (st.sw w).isSome ∧ nd = ω.v.nv (honestMsgSite w) ∧
                inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val)
                  (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
              some (ω.wotsRaw w ⟨c, lt_of_lt_of_le h.2.2.1 (htSearchCap_le mWots w.l.val)⟩)
            else none
        | none => none

/-- Update `DetState` upon observing a Case-2 query `q` with answer `y`. Only fires on the FIRST
    occurrence of `q` (`q ∉ st.seenCase2`). -/
noncomputable def recordBadDet {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (q : Query) (y : BitVec 256) : DetState := by
  classical
  exact
    if q ∈ st.seenCase2 then st
    else
      let st0 := { st with seenCase2 := q :: st.seenCase2 }
      match frame q with
      | some (s, xs) =>
          let parentHit : Bool :=
            match firstUndisclosedIdx st.sd st.sw 0 (parents s) with
            | none => false
            | some (i, u) => decide (xs[i]? = some (labelNode ω.v u))
          let outputHit : Bool := decide (matchesSite ω.v s (nz (siteNarrow s) (ansNode y)))
          { st0 with badNow := st.badNow || parentHit || outputHit }
      | none =>
        if queryTag q = TAG_PRF then
          { st0 with badNow := st.badNow || decide (extractSkSeed q = skSeedOf ω.sk) }
        else if queryTag q = TAG_PRF_MSG then
          { st0 with badNow := st.badNow || decide (extractSkPrf q = skPrfOf ω.sk) }
        else
          match hMsgFrame q with
          | some (_, r, msg) =>
              let rHit : Bool := decide (msg ∉ st.signedMsgs ∧ r = ω.rLo msg)
              { st0 with badNow := st.badNow || rHit, tag3Ans := y :: st.tag3Ans }
          | none =>
            match wotsFrame q with
            | some (w, _, nd) =>
                let ndHit : Bool := decide (st.sw w = none ∧ nd = ω.v.nv (honestMsgSite w))
                { st0 with badNow := st.badNow || ndHit, tag4Ans := (w, y) :: st.tag4Ans }
            | none => st0

/-- Final bad predicate of the detached game, combining immediate hits with end-of-game
    BGS coverage (`tag3Ans`) and WOTS codeword collisions (`tag4Ans`). -/
def finalBad (st : DetState) : Bool :=
  st.badNow ||
  st.tag3Ans.any (fun y => decide (hMsgCovered st.sd y)) ||
  st.tag4Ans.any (fun p =>
    match st.sw p.1 with
    | some (_, cw0) => decide (decodeWots p.1.l.val p.2 = some cw0)
    | none => false)

/-- Pure detached signing step from `ω` updating `(sd, sw, signedMsgs, log)`. -/
noncomputable def signStepDet {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message) :
    Option (Bytes S_BYTES) × DetState :=
  match firstSome decodeHMsg mFts (ω.ftsRaw msg) with
  | none => (none, { st with log := st.log ++ [⟨msg, none⟩] })
  | some (ctrFts, gd) =>
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      let w0 := firstSome (decodeWots 0) (htSearchCap mWots 0)
        (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos)))
      let w1 := firstSome (decodeWots 1) (htSearchCap mWots 1)
        (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos)))
      let w2 := firstSome (decodeWots 2) (htSearchCap mWots 2)
        (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos)))
      let w3 := firstSome (decodeWots 3) (htSearchCap mWots 3)
        (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos)))
      match w0, w1, w2, w3 with
      | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
          let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
          let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
          let sig := encodeSig {
            r := ω.rLo msg
            nodes := canonicalSigNodes ω.v gd cws
            ctrFts := BitVec.ofNat 26 ctrFts
            ctrsHt := fun l => BitVec.ofNat 24 (ctrs l)
          }
          (some sig, { st with
            sd := gd :: st.sd
            sw := updateSw4 st.sw pos ctrs cws
            signedMsgs := msg :: st.signedMsgs
            log := st.log ++ [⟨msg, some sig⟩] })
      | _, _, _, _ => (none, { st with log := st.log ++ [⟨msg, none⟩] })

private theorem signStepDet_fst {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message) :
    (signStepDet ω st msg).1 = signFromSecrets ω msg := by
  unfold signStepDet signFromSecrets
  generalize firstSome decodeHMsg mFts (ω.ftsRaw msg) = oFts
  rcases oFts with _ | ⟨ctrFts, gd⟩
  · rfl
  · dsimp only
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    generalize firstSome (decodeWots 0) (htSearchCap mWots 0)
      (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos))) = o0
    generalize firstSome (decodeWots 1) (htSearchCap mWots 1)
      (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos))) = o1
    generalize firstSome (decodeWots 2) (htSearchCap mWots 2)
      (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos))) = o2
    generalize firstSome (decodeWots 3) (htSearchCap mWots 3)
      (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos))) = o3
    rcases o0 with _ | ⟨c0, cw0⟩; · rfl
    rcases o1 with _ | ⟨c1, cw1⟩; · rfl
    rcases o2 with _ | ⟨c2, cw2⟩; · rfl
    rcases o3 with _ | ⟨c3, cw3⟩; · rfl
    rfl

/-- Single hash query step in `detachedGame`. -/
noncomputable def detachedQuery {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (q : Query) :
    OracleComp World (BitVec 256 × DetState) :=
  match allowedAns ω st q with
  | some ans => pure (ans, st)
  | none => do
      let y ← (liftM (World.query (.inr q)) : OracleComp World (BitVec 256))
      pure (y, recordBadDet ω st q y)

/-- Run a `HashSpec` computation (such as cut verification) through `detachedQuery`. -/
noncomputable def detachedRunHash {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) :
    OracleComp HashSpec α → DetState → OracleComp World (α × DetState) :=
  OracleComp.construct
    (fun a st => pure (a, st))
    (fun q _ recur st =>
      detachedQuery ω st q >>= fun p => recur p.1 p.2)

/-- Run `adv` in the detached game with budget `rem` and lifetime cap `srem`. -/
noncomputable def detachedInteract {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) :
    OracleComp (World + SigningSpec bgs4Sizes) α → Nat → Nat → DetState →
    OracleComp World (Option (α × Nat) × DetState) :=
  OracleComp.construct
    (fun a rem _ st => pure (some (a, rem), st))
    (fun q _ recur rem srem st =>
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            recur x rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else detachedQuery ω st hq >>= fun p => recur p.1 (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else
            let p := signStepDet ω st msg
            recur p.1 (rem - 1) (srem - 1) p.2)

private theorem detachedInteract_pure {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (a : α) (rem srem : Nat) (st : DetState) :
    detachedInteract ω (pure a) rem srem st = pure (some (a, rem), st) := by
  simp [detachedInteract]

private theorem detachedInteract_query {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (q : (World + SigningSpec bgs4Sizes).Domain)
    (k : (World + SigningSpec bgs4Sizes).Range q → OracleComp (World + SigningSpec bgs4Sizes) α)
    (rem srem : Nat) (st : DetState) :
    detachedInteract ω ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) q) :
        OracleComp (World + SigningSpec bgs4Sizes) _) >>= k) rem srem st =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteract ω (k x) rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else detachedQuery ω st hq >>= fun p => detachedInteract ω (k p.1) (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else
            let p := signStepDet ω st msg
            detachedInteract ω (k p.1) (rem - 1) (srem - 1) p.2 := by
  cases q with
  | inl qW => cases qW <;> simp [detachedInteract]
  | inr _ => simp [detachedInteract]

/-- Full detached game returning `finalBad stFinal : Bool`. -/
noncomputable def detachedGame {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (Q : Nat) (adv : Adversary bgs4Sizes) :
    OracleComp World Bool := do
  let pk := nodeLo (ω.v.nv topRootSite)
  let (res, st1) ← detachedInteract ω (adv pk) Q (min Q LIFETIME) initDetState
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then
        pure (finalBad st1)
      else
        let (_, st2) ← detachedRunHash ω
          (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st1
        pure (finalBad st2)
  | _ => pure (finalBad st1)

/-! #### 5b (cont.). Footprint Inclusion for `detachedGame` -/

private theorem footprint_bind_subset_union {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (D : Finset Query)
    (hp : footprint p ⊆ D) (hk : ∀ x, footprint (k x) ⊆ D) :
    footprint (p >>= k) ⊆ D := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    intro r hr
    cases q with
    | inl coin =>
      obtain ⟨v, hv⟩ := (mem_footprint_query_inl coin _ r).mp hr
      exact ih v (fun q' hq' => hp ((mem_footprint_query_inl coin f q').mpr ⟨v, hq'⟩)) hv
    | inr hq =>
      rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
      · exact hp ((mem_footprint_query_inr r f r).mpr (Or.inl rfl))
      · exact ih v (fun q' hq' => hp ((mem_footprint_query_inr hq f q').mpr (Or.inr ⟨v, hq'⟩))) hv

private theorem footprint_cut_mono {α : Type} (p : OracleComp HashSpec α) :
    ∀ {r1 r2 : Nat}, r1 ≤ r2 →
      footprint (liftM (cut (fun _ => 1) p r1) : OracleComp World _) ⊆
      footprint (liftM (cut (fun _ => 1) p r2) : OracleComp World _) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro _ _ _; simp [cut_pure]
  | query_bind q k ih =>
    intro r1 r2 hle
    rw [cut_query, cut_query]
    by_cases h1 : 1 ≤ r1
    · have h2 : 1 ≤ r2 := le_trans h1 hle
      rw [if_pos h1, if_pos h2]
      intro r hr
      change r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>=
        fun v => liftM (cut (fun _ => 1) (k v) (r1 - 1))) at hr
      change r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>=
        fun v => liftM (cut (fun _ => 1) (k v) (r2 - 1)))
      rcases (mem_footprint_query_inr q _ r).mp hr with rfl | ⟨v, hv⟩
      · exact (mem_footprint_query_inr r _ r).mpr (Or.inl rfl)
      · exact (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨v, ih v (by omega) hv⟩)
    · rw [if_neg h1]
      intro r hr; simp at hr

private theorem footprint_detachedRunHash_subset {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp HashSpec α) :
    ∀ st, footprint (detachedRunHash ω p st) ⊆ footprint (liftM p : OracleComp World α) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro st; simp [detachedRunHash]
  | query_bind q k ih =>
    intro st
    change footprint (detachedQuery ω st q >>= fun p => detachedRunHash ω (k p.1) p.2) ⊆
      footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun v => liftM (k v))
    unfold detachedQuery
    cases allowedAns ω st q with
    | some ans =>
      simp only [pure_bind]
      exact (ih ans st).trans (fun r hr => (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨ans, hr⟩))
    | none =>
      simp only [bind_assoc, pure_bind]
      intro r hr
      rcases (mem_footprint_query_inr q _ r).mp hr with rfl | ⟨v, hv⟩
      · exact (mem_footprint_query_inr r _ r).mpr (Or.inl rfl)
      · exact (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨v, ih v _ hv⟩)

private theorem detachedInteract_rem_le {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem st r, r ∈ support (detachedInteract ω p rem srem st) →
      ∀ a remAfter, r.1 = some (a, remAfter) → remAfter ≤ rem := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st r hr a' remAfter h1
    simp only [detachedInteract, OracleComp.construct_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; injection h1 with hp; rw [(Prod.mk.inj hp).2]
  | query_bind q k ih =>
    intro rem srem st r hr a' remAfter h1
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        change r ∈ support ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
          detachedInteract ω (k x) rem srem st) at hr
        rw [mem_support_bind_iff] at hr
        rcases hr with ⟨x, _, hkx⟩
        exact ih x rem srem st r hkx a' remAfter h1
      | inr hq =>
        change r ∈ support (if rem = 0 then pure (none, st)
          else detachedQuery ω st hq >>= fun p => detachedInteract ω (k p.1) (rem - 1) srem p.2) at hr
        by_cases h0 : rem = 0
        · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr
          subst hr; cases h1
        · rw [if_neg h0, mem_support_bind_iff] at hr
          rcases hr with ⟨p, _, hkp⟩
          exact le_trans (ih p.1 (rem - 1) srem p.2 r hkp a' remAfter h1) (Nat.sub_le _ _)
    | inr msg =>
      change r ∈ support (if rem = 0 ∨ srem = 0 then pure (none, st)
        else let p := signStepDet ω st msg; detachedInteract ω (k p.1) (rem - 1) (srem - 1) p.2) at hr
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr
        subst hr; cases h1
      · rw [if_neg h0] at hr
        exact le_trans (ih _ (rem - 1) (srem - 1) _ r hr a' remAfter h1) (Nat.sub_le _ _)

private theorem footprint_detachedInteract_subset {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem st, footprint (detachedInteract ω p rem srem st) ⊆ interactFootprint p rem := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem st; simp [detachedInteract, interactFootprint]
  | query_bind q k ih =>
    intro rem srem st
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        change footprint ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteract ω (k x) rem srem st) ⊆
          (finsetUniv (unifSpec.Range coin)).biUnion (fun x => interactFootprint (k x) rem)
        intro r hr
        obtain ⟨x, hx⟩ := (mem_footprint_query_inl coin _ r).mp hr
        exact Finset.mem_biUnion.mpr ⟨x, mem_finsetUniv x, ih x rem srem st hx⟩
      | inr hq =>
        change footprint (if rem = 0 then pure (none, st)
            else detachedQuery ω st hq >>= fun p => detachedInteract ω (k p.1) (rem - 1) srem p.2) ⊆
          (if rem = 0 then ∅
            else insert hq ((finsetUniv (BitVec 256)).biUnion (fun ans => interactFootprint (k ans) (rem - 1))))
        by_cases h0 : rem = 0
        · simp [h0]
        · rw [if_neg h0, if_neg h0]
          unfold detachedQuery
          cases allowedAns ω st hq with
          | some ans =>
            simp only [pure_bind]
            intro r hr
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨ans, mem_finsetUniv ans, ih ans (rem - 1) srem st hr⟩)
          | none =>
            simp only [bind_assoc, pure_bind]
            intro r hr
            rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
            · exact Finset.mem_insert_self r _
            · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, mem_finsetUniv v, ih v (rem - 1) srem _ hv⟩)
    | inr msg =>
      change footprint (if rem = 0 ∨ srem = 0 then pure (none, st)
          else let p := signStepDet ω st msg; detachedInteract ω (k p.1) (rem - 1) (srem - 1) p.2) ⊆
        (if rem = 0 then ∅
          else (finsetUniv (Option (Bytes S_BYTES))).biUnion (fun osig => interactFootprint (k osig) (rem - 1)))
      by_cases h0 : rem = 0
      · simp [h0]
      · rw [if_neg h0]
        by_cases hs0 : srem = 0
        · simp [hs0]
        · rw [if_neg (by simp [h0, hs0])]
          intro r hr
          exact Finset.mem_biUnion.mpr ⟨(signStepDet ω st msg).1, mem_finsetUniv _, ih _ (rem - 1) (srem - 1) _ hr⟩

private theorem footprint_bind_subset_support {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (D : Finset Query)
    (hp : footprint p ⊆ D) (hk : ∀ x ∈ support p, footprint (k x) ⊆ D) :
    footprint (p >>= k) ⊆ D := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a (by simp)
  | query_bind q f ih =>
    rw [bind_assoc]
    intro r hr
    cases q with
    | inl coin =>
      obtain ⟨v, hv⟩ := (mem_footprint_query_inl coin _ r).mp hr
      exact ih v (fun q' hq' => hp ((mem_footprint_query_inl coin f q').mpr ⟨v, hq'⟩))
        (fun x hx => hk x ((mem_support_bind_iff _ _ _).mpr ⟨v, by simp, hx⟩)) hv
    | inr hq =>
      rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
      · exact hp ((mem_footprint_query_inr r f r).mpr (Or.inl rfl))
      · exact ih v (fun q' hq' => hp ((mem_footprint_query_inr hq f q').mpr (Or.inr ⟨v, hq'⟩)))
          (fun x hx => hk x ((mem_support_bind_iff _ _ _).mpr ⟨v, by simp, hx⟩)) hv

theorem footprint_detachedGame_subset_allDomain {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (Q : Nat) (adv : Adversary bgs4Sizes) :
    footprint (detachedGame ω Q adv) ⊆ allDomain Q adv := by
  unfold detachedGame
  set pk := nodeLo (ω.v.nv topRootSite)
  apply footprint_bind_subset_support
  · exact (footprint_detachedInteract_subset ω (adv pk) Q (min Q LIFETIME) initDetState).trans
      (interactFootprint_subset_allDomain Q adv pk)
  · intro ⟨res, st1⟩ hres
    cases res with
    | none => simp
    | some p =>
      rcases p with ⟨osig, remAfter⟩
      cases osig with
      | none => simp
      | some forgery =>
        dsimp only
        have hremLe : remAfter ≤ Q :=
          detachedInteract_rem_le ω (adv pk) Q (min Q LIFETIME) initDetState (some (some forgery, remAfter), st1) hres _ _ rfl
        split_ifs
        · simp
        · apply footprint_bind_subset_union
          · refine (footprint_detachedRunHash_subset ω _ st1).trans ?_
            refine (footprint_cut_mono _ hremLe).trans ?_
            intro q hq
            apply verifyFootprint_subset_allDomain Q adv pk
            unfold verifyFootprint
            exact Finset.mem_biUnion.mpr ⟨forgery.message, mem_finsetUniv _,
              Finset.mem_biUnion.mpr ⟨forgery.signature, mem_finsetUniv _, hq⟩⟩
          · intro _; simp

/-! #### 5b (cont.). Pointwise Identical-Until-Bad and Zero-Forgery (`fixed_realOnSecrets_le_detached`) -/

private theorem eval_cut_some_eq {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    ∀ (rem : Nat) (res : α),
      evalWithAnswerFn h (cut (fun _ => 1) p rem) = some res →
      evalWithAnswerFn h p = res ∧
      ∀ q ∈ queriedOn h p, q ∈ queriedOn h (cut (fun _ => 1) p rem) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem res hcut
    simp only [cut_pure, evalWithAnswerFn_pure, Option.some.injEq] at hcut
    exact ⟨hcut, fun q hq => by simp [queriedOn] at hq⟩
  | query_bind q k ih =>
    intro rem res hcut
    rw [cut_query] at hcut ⊢
    by_cases h1 : 1 ≤ rem
    · rw [if_pos h1] at hcut ⊢
      change evalWithAnswerFn h (cut (fun _ => 1) (k (h q)) (rem - 1)) = some res at hcut
      obtain ⟨heq, hsub⟩ := ih (h q) (rem - 1) res hcut
      refine ⟨heq, fun q' hq' => ?_⟩
      change q' ∈ q :: queriedOn h (k (h q)) at hq'
      change q' ∈ q :: queriedOn h (cut (fun _ => 1) (k (h q)) (rem - 1))
      rcases List.mem_cons.mp hq' with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem q (hsub q' hrest)
    · rw [if_neg h1, evalWithAnswerFn_pure] at hcut; cases hcut

/-- Invariant on `DetState` independent of `base`. -/
private structure DetInv {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) : Prop where
  hcons : SignedConsistent st.sd st.sw
  hswRaw : ∀ w ctr0 cw0, st.sw w = some (ctr0, cw0) →
    firstSome (decodeWots w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) = some (ctr0, cw0)
  hmsgs : ∀ m ∈ st.signedMsgs, ∃ sig', st.log.Contains m sig' ∧ signFromSecrets ω m = some sig'

/-- Invariant holding on all logged Case-2 queries whenever `st.badNow = false`. -/
private def BadInv {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) (st : DetState) : Prop :=
  st.badNow = false →
    ∀ q ∈ st.seenCase2,
      fullOverlay base ω q = base q ∧
      (∀ s xs, frame q = some (s, xs) → ¬ matchesSite ω.v s (nz (siteNarrow s) (ansNode (base q)))) ∧
      (∀ c r m, hMsgFrame q = some (c, r, m) → base q ∈ st.tag3Ans) ∧
      (∀ w c nd, wotsFrame q = some (w, c, nd) → (w, base q) ∈ st.tag4Ans)

private theorem detInv_init {mFts mWots : Nat} (ω : FullSecrets mFts mWots) : DetInv ω initDetState :=
  ⟨signedConsistent_empty, fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩

private theorem badInv_init {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) : BadInv ω base initDetState :=
  fun _ _ h => by cases h

private theorem allowedAns_eq_fullOverlay {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (st : DetState) {q : Query} {ans : BitVec 256} (hal : allowedAns ω st q = some ans) :
    fullOverlay base ω q = ans := by
  classical
  unfold allowedAns at hal
  cases h0 : frame q with
  | some p0 =>
    rcases p0 with ⟨s, xs⟩
    rw [h0] at hal; dsimp only at hal
    split_ifs at hal with hcond
    injection hal with hans; subst hans
    have htag : queryTag q = TAG_CIRCUIT := queryTag_eq_zero_of_frame h0
    have hfo := fullOverlay_of_queryTag_lt_two base ω (by rw [htag]; simp [TAG_CIRCUIT])
    rw [hfo]
    unfold circuitOverlay
    rw [prfFrame_eq_none_of_frame h0, h0]; dsimp only
    rw [if_pos hcond.1]
  | none =>
    rw [h0] at hal
    cases h3 : hMsgFrame q with
    | some p3 =>
      rcases p3 with ⟨c, r, msg⟩
      rw [h3] at hal; dsimp only at hal
      split_ifs at hal with hcond
      injection hal with hans; subst hans
      rw [fullOverlay_of_hMsgFrame base ω h3, dif_pos hcond.2]
    | none =>
      rw [h3] at hal
      cases h4 : wotsFrame q with
      | some p4 =>
        rcases p4 with ⟨w, c, nd⟩
        rw [h4] at hal; dsimp only at hal
        split_ifs at hal with hcond
        injection hal with hans; subst hans
        rw [fullOverlay_of_wotsFrame base ω h4, dif_pos hcond.2]
      | none =>
        rw [h4] at hal; cases hal

private theorem recordBadDet_step {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) (st : DetState)
    (hbi : BadInv ω base st) (q : Query) (hnone : allowedAns ω st q = none) :
    let st' := recordBadDet ω st q (base q)
    (st'.badNow = false → st.badNow = false ∧ fullOverlay base ω q = base q) ∧
    BadInv ω base st' ∧
    st'.sd = st.sd ∧ st'.sw = st.sw ∧ st'.signedMsgs = st.signedMsgs ∧ st'.log = st.log := by
  classical
  dsimp only
  unfold recordBadDet
  by_cases hseen : q ∈ st.seenCase2
  · rw [if_pos hseen]
    refine ⟨fun hnb => ⟨hnb, (hbi hnb q hseen).1⟩, hbi, rfl, rfl, rfl, rfl⟩
  · rw [if_neg hseen]; dsimp only
    have hcases : ∀ (bNew : Bool) (t3 : List (BitVec 256)) (t4 : List (WotsLeaf × BitVec 256)),
        (∀ x ∈ st.tag3Ans, x ∈ t3) → (∀ x ∈ st.tag4Ans, x ∈ t4) →
        ((st.badNow || bNew) = false →
          fullOverlay base ω q = base q ∧
          (∀ s xs, frame q = some (s, xs) → ¬ matchesSite ω.v s (nz (siteNarrow s) (ansNode (base q)))) ∧
          (∀ c r m, hMsgFrame q = some (c, r, m) → base q ∈ t3) ∧
          (∀ w c nd, wotsFrame q = some (w, c, nd) → (w, base q) ∈ t4)) →
        let st' : DetState := { st with seenCase2 := q :: st.seenCase2, badNow := st.badNow || bNew, tag3Ans := t3, tag4Ans := t4 }
        (st'.badNow = false → st.badNow = false ∧ fullOverlay base ω q = base q) ∧
        BadInv ω base st' ∧
        st'.sd = st.sd ∧ st'.sw = st.sw ∧ st'.signedMsgs = st.signedMsgs ∧ st'.log = st.log := by
      intro bNew t3 t4 ht3 ht4 hqProp
      refine ⟨fun hnb => ⟨(Bool.or_eq_false_iff.mp hnb).1, (hqProp hnb).1⟩, ?_, rfl, rfl, rfl, rfl⟩
      intro hnb q' hq'
      rcases List.mem_cons.mp hq' with rfl | hrest
      · exact hqProp hnb
      · obtain ⟨h1, h2, h3, h4⟩ := hbi (Bool.or_eq_false_iff.mp hnb).1 q' hrest
        exact ⟨h1, h2, fun c r m hm => ht3 _ (h3 c r m hm), fun w c nd hw => ht4 _ (h4 w c nd hw)⟩
    cases h0 : frame q with
    | some p0 =>
      rcases p0 with ⟨s, xs⟩
      dsimp only
      rw [Bool.or_assoc]
      apply hcases _ st.tag3Ans st.tag4Ans (fun _ h => h) (fun _ h => h)
      intro hnb
      have hnb2 := (Bool.or_eq_false_iff.mp hnb).2
      have hparF := (Bool.or_eq_false_iff.mp hnb2).1
      have houtF := (Bool.or_eq_false_iff.mp hnb2).2
      have htag : queryTag q = TAG_CIRCUIT := queryTag_eq_zero_of_frame h0
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [fullOverlay_of_queryTag_lt_two base ω (by rw [htag]; simp [TAG_CIRCUIT])]
        unfold circuitOverlay
        rw [prfFrame_eq_none_of_frame h0, h0]; dsimp only
        by_cases hxs : xs = (parents s).map (labelNode ω.v)
        · exfalso
          have hnotAll : ¬ ∀ u ∈ parents s, Disclosed st.sd st.sw u := by
            intro hall
            unfold allowedAns at hnone
            rw [h0] at hnone; dsimp only at hnone
            rw [if_pos ⟨hxs, hall⟩] at hnone; cases hnone
          cases hfu : firstUndisclosedIdx st.sd st.sw 0 (parents s) with
          | none => exact hnotAll ((firstUndisclosedIdx_eq_none_iff st.sd st.sw (parents s) 0).mp hfu)
          | some p =>
            rcases p with ⟨i, u⟩
            obtain ⟨_, hlt, hget, _, _⟩ := firstUndisclosedIdx_eq_some st.sd st.sw (parents s) 0 i u hfu
            simp only [Nat.sub_zero] at hlt hget
            have hxsGet : xs[i]? = some (labelNode ω.v u) := by
              rw [hxs, List.getElem?_map, hget]; rfl
            rw [hfu] at hparF; simp [hxsGet] at hparF
        · rw [if_neg hxs]
      · intro s' xs' h0'
        rw [h0] at h0'; injection h0' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        simpa using houtF
      · intro c r m hm
        have := queryTag_of_hMsgFrame hm; rw [htag] at this; simp [TAG_CIRCUIT, TAG_H_MSG] at this
      · intro w c nd hw
        have := queryTag_of_wotsFrame hw; rw [htag] at this; simp [TAG_CIRCUIT, TAG_H_WOTS] at this
    | none =>
      by_cases htag1 : queryTag q = TAG_PRF
      · rw [if_pos htag1]
        apply hcases _ st.tag3Ans st.tag4Ans (fun _ h => h) (fun _ h => h)
        intro hnb
        have hskNe : extractSkSeed q ≠ skSeedOf ω.sk := by simpa using (Bool.or_eq_false_iff.mp hnb).2
        refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
          (fun c r m hm => by have := queryTag_of_hMsgFrame hm; rw [htag1] at this; simp [TAG_PRF, TAG_H_MSG] at this),
          (fun w c nd hw => by have := queryTag_of_wotsFrame hw; rw [htag1] at this; simp [TAG_PRF, TAG_H_WOTS] at this)⟩
        rw [fullOverlay_of_queryTag_lt_two base ω (by rw [htag1]; simp [TAG_PRF])]
        unfold circuitOverlay
        have hprfNone : prfFrame (skSeedOf ω.sk) q = none := by
          cases hp : prfFrame (skSeedOf ω.sk) q with
          | none => rfl
          | some r => exact absurd (extractSkSeed_of_prfFrame hp).2 hskNe
        rw [hprfNone, h0]
      · rw [if_neg htag1]
        by_cases htag2 : queryTag q = TAG_PRF_MSG
        · rw [if_pos htag2]
          apply hcases _ st.tag3Ans st.tag4Ans (fun _ h => h) (fun _ h => h)
          intro hnb
          have hskNe : extractSkPrf q ≠ skPrfOf ω.sk := by simpa using (Bool.or_eq_false_iff.mp hnb).2
          refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
            (fun c r m hm => by have := queryTag_of_hMsgFrame hm; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_MSG] at this),
            (fun w c nd hw => by have := queryTag_of_wotsFrame hw; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_WOTS] at this)⟩
          have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
            cases hp : prfMsgFrame (skPrfOf ω.sk) q with
            | none => rfl
            | some m => exact absurd (queryTag_of_prfMsgFrame hp).2 hskNe
          have h3 : hMsgFrame q = none := by
            cases hm : hMsgFrame q with
            | none => rfl
            | some r => have := queryTag_of_hMsgFrame hm; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_MSG] at this
          have h4 : wotsFrame q = none := by
            cases hw : wotsFrame q with
            | none => rfl
            | some r => have := queryTag_of_wotsFrame hw; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_WOTS] at this
          have h1 : prfFrame (skSeedOf ω.sk) q = none := by
            cases hp : prfFrame (skSeedOf ω.sk) q with
            | none => rfl
            | some r => have := queryTag_eq_prf_of_prfFrame hp; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_PRF] at this
          unfold fullOverlay; rw [h2, h3, h4]; unfold circuitOverlay; rw [h1, h0]
        · rw [if_neg htag2]
          cases h3 : hMsgFrame q with
          | some p3 =>
            rcases p3 with ⟨c, r, msg⟩
            dsimp only
            apply hcases _ (base q :: st.tag3Ans) st.tag4Ans (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
            intro hnb
            have hrNot : ¬ (msg ∉ st.signedMsgs ∧ r = ω.rLo msg) := by
              simpa using (Bool.or_eq_false_iff.mp hnb).2
            have htag : queryTag q = TAG_H_MSG := queryTag_of_hMsgFrame h3
            refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
              (fun _ _ _ _ => List.mem_cons_self),
              (fun w c' nd hw => by have := queryTag_of_wotsFrame hw; rw [htag] at this; simp [TAG_H_MSG, TAG_H_WOTS] at this)⟩
            rw [fullOverlay_of_hMsgFrame base ω h3]
            have hnot : ¬ (r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c) := by
              rintro ⟨hrEq, hpref⟩
              by_cases hm : msg ∈ st.signedMsgs
              · unfold allowedAns at hnone
                rw [h0, h3] at hnone; dsimp only at hnone
                rw [dif_pos ⟨hm, hrEq, hpref⟩] at hnone; cases hnone
              · exact hrNot ⟨hm, hrEq⟩
            rw [dif_neg hnot]
          | none =>
            cases h4 : wotsFrame q with
            | some p4 =>
              rcases p4 with ⟨w, c, nd⟩
              dsimp only
              apply hcases _ st.tag3Ans ((w, base q) :: st.tag4Ans) (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
              intro hnb
              have hndNot : ¬ (st.sw w = none ∧ nd = ω.v.nv (honestMsgSite w)) := by
                simpa using (Bool.or_eq_false_iff.mp hnb).2
              refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
                (fun c' r' m' hm => by rw [h3] at hm; cases hm),
                (fun w' c' nd' hw' => by
                  rw [h4] at hw'; injection hw' with hp; rw [(Prod.mk.inj hp).1]; exact List.mem_cons_self)⟩
              rw [fullOverlay_of_wotsFrame base ω h4]
              have hnot : ¬ (nd = ω.v.nv (honestMsgSite w) ∧ inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c) := by
                rintro ⟨hndEq, hpref⟩
                cases hsw : st.sw w with
                | none => exact hndNot ⟨hsw, hndEq⟩
                | some p =>
                  unfold allowedAns at hnone
                  rw [h0, h3, h4] at hnone; dsimp only at hnone
                  rw [dif_pos ⟨by rw [hsw]; rfl, hndEq, hpref⟩] at hnone; cases hnone
              rw [dif_neg hnot]
            | none =>
              have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
                cases hp : prfMsgFrame (skPrfOf ω.sk) q with
                | none => rfl
                | some m => exact absurd (queryTag_of_prfMsgFrame hp).1 htag2
              have h1 : prfFrame (skSeedOf ω.sk) q = none := by
                cases hp : prfFrame (skSeedOf ω.sk) q with
                | none => rfl
                | some r => exact absurd (queryTag_eq_prf_of_prfFrame hp) htag1
              dsimp only
              refine ⟨fun hnb => ⟨hnb, by unfold fullOverlay; rw [h2, h3, h4]; unfold circuitOverlay; rw [h1, h0]⟩,
                ?_, rfl, rfl, rfl, rfl⟩
              intro hnb q' hq'
              rcases List.mem_cons.mp hq' with rfl | hrest
              · exact ⟨by unfold fullOverlay; rw [h2, h3, h4]; unfold circuitOverlay; rw [h1, h0],
                  (fun s xs h => by rw [h0] at h; cases h),
                  (fun c r m h => by rw [h3] at h; cases h),
                  (fun w c nd h => by rw [h4] at h; cases h)⟩
              · exact hbi hnb q' hrest

private theorem detInv_signStepDet {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) (st : DetState)
    (hdi : DetInv ω st) (hbi : BadInv ω base st) (msg : Message) :
    DetInv ω (signStepDet ω st msg).2 ∧ BadInv ω base (signStepDet ω st msg).2 ∧
    (signStepDet ω st msg).2.log = st.log ++ [⟨msg, signFromSecrets ω msg⟩] := by
  have hfst := signStepDet_fst ω st msg
  have hlogMono : ∀ (x : SigningLog bgs4Sizes) (m : Message) (s' : Bytes S_BYTES),
      st.log.Contains m s' → (st.log ++ x).Contains m s' := by
    rintro x m s' ⟨e, he, h1, h2⟩
    exact ⟨e, List.mem_append_left x he, h1, h2⟩
  unfold signStepDet at hfst ⊢
  generalize hf : firstSome decodeHMsg mFts (ω.ftsRaw msg) = oFts at hfst ⊢
  rcases oFts with _ | ⟨ctrFts, gd⟩
  · dsimp only at hfst ⊢
    refine ⟨⟨hdi.hcons, hdi.hswRaw, fun m hm => let ⟨s', hl, hs⟩ := hdi.hmsgs m hm; ⟨s', hlogMono _ m s' hl, hs⟩⟩,
      hbi, by rw [← hfst]⟩
  · dsimp only at hfst ⊢
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    generalize hw0 : firstSome (decodeWots 0) (htSearchCap mWots 0)
      (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos))) = o0 at hfst ⊢
    generalize hw1 : firstSome (decodeWots 1) (htSearchCap mWots 1)
      (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos))) = o1 at hfst ⊢
    generalize hw2 : firstSome (decodeWots 2) (htSearchCap mWots 2)
      (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos))) = o2 at hfst ⊢
    generalize hw3 : firstSome (decodeWots 3) (htSearchCap mWots 3)
      (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos))) = o3 at hfst ⊢
    rcases o0 with _ | ⟨c0, cw0⟩
    · dsimp only at hfst ⊢
      exact ⟨⟨hdi.hcons, hdi.hswRaw, fun m hm => let ⟨s', hl, hs⟩ := hdi.hmsgs m hm; ⟨s', hlogMono _ m s' hl, hs⟩⟩,
        hbi, by rw [← hfst]⟩
    rcases o1 with _ | ⟨c1, cw1⟩
    · dsimp only at hfst ⊢
      exact ⟨⟨hdi.hcons, hdi.hswRaw, fun m hm => let ⟨s', hl, hs⟩ := hdi.hmsgs m hm; ⟨s', hlogMono _ m s' hl, hs⟩⟩,
        hbi, by rw [← hfst]⟩
    rcases o2 with _ | ⟨c2, cw2⟩
    · dsimp only at hfst ⊢
      exact ⟨⟨hdi.hcons, hdi.hswRaw, fun m hm => let ⟨s', hl, hs⟩ := hdi.hmsgs m hm; ⟨s', hlogMono _ m s' hl, hs⟩⟩,
        hbi, by rw [← hfst]⟩
    rcases o3 with _ | ⟨c3, cw3⟩
    · dsimp only at hfst ⊢
      exact ⟨⟨hdi.hcons, hdi.hswRaw, fun m hm => let ⟨s', hl, hs⟩ := hdi.hmsgs m hm; ⟨s', hlogMono _ m s' hl, hs⟩⟩,
        hbi, by rw [← hfst]⟩
    dsimp only at hfst ⊢
    let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
    let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
    have hFirst4 : ∀ l : Fin D_LAYERS,
        firstSome (decodeWots l.val) (htSearchCap mWots l.val)
          (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) (ω.wotsRaw (wotsLeafOfPos l pos))) =
          some (ctrs l, cws l) := by
      intro l; fin_cases l
      · exact hw0
      · exact hw1
      · exact hw2
      · exact hw3
    have hagree : ∀ l : Fin D_LAYERS, ∀ p, st.sw (wotsLeafOfPos l pos) = some p → p = (ctrs l, cws l) := by
      intro l p hp
      have h1 := hdi.hswRaw _ p.1 p.2 hp
      change firstSome (decodeWots l.val) (htSearchCap mWots l.val)
        (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) (ω.wotsRaw (wotsLeafOfPos l pos))) = some (p.1, p.2) at h1
      rw [hFirst4 l] at h1
      have h2 := Option.some.inj h1
      exact Prod.ext (Prod.mk.inj h2).1.symm (Prod.mk.inj h2).2.symm
    have hval : ∀ l : Fin D_LAYERS, wotsValid l.val (cws l) := by
      intro l
      obtain ⟨_, hdec, _, _⟩ := firstSome_some_spec (decodeWots l.val) (htSearchCap mWots l.val) _ (ctrs l) (cws l) (hFirst4 l)
      exact ((decodeWots_some_iff l.val _ _).mp hdec).2
    refine ⟨⟨signedConsistent_updateSw4 hdi.hcons gd ctrs cws hagree hval, ?_, ?_⟩, hbi, by rw [← hfst]⟩
    · intro w ctr' cw' hw'
      change updateSw4 st.sw pos ctrs cws w = some (ctr', cw') at hw'
      by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
      · rcases hex with ⟨l, rfl⟩
        have hu := updateSw4_apply_layer st.sw pos ctrs cws l
        rw [hu] at hw'
        have hp := Option.some.inj hw'
        have h1 : ctrs l = ctr' := (Prod.mk.inj hp).1
        have h2 : cws l = cw' := (Prod.mk.inj hp).2
        rw [← h1, ← h2]; exact hFirst4 l
      · push Not at hex
        rw [updateSw4_apply_of_ne _ _ _ _ hex] at hw'
        exact hdi.hswRaw w ctr' cw' hw'
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · refine ⟨_, ?_, hfst.symm⟩
        exact ⟨⟨m, some _⟩, List.mem_append_right st.log List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨s', hl, hs⟩ := hdi.hmsgs m hrest
        exact ⟨s', hlogMono _ m s' hl, hs⟩

private theorem signStepDet_badNow {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (msg : Message) :
    (signStepDet ω st msg).2.badNow = st.badNow := by
  unfold signStepDet
  generalize firstSome decodeHMsg mFts (ω.ftsRaw msg) = oFts
  rcases oFts with _ | ⟨ctrFts, gd⟩
  · rfl
  · dsimp only
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    generalize firstSome (decodeWots 0) (htSearchCap mWots 0)
      (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos))) = o0
    generalize firstSome (decodeWots 1) (htSearchCap mWots 1)
      (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos))) = o1
    generalize firstSome (decodeWots 2) (htSearchCap mWots 2)
      (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos))) = o2
    generalize firstSome (decodeWots 3) (htSearchCap mWots 3)
      (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos))) = o3
    rcases o0 with _ | ⟨c0, cw0⟩; · rfl
    rcases o1 with _ | ⟨c1, cw1⟩; · rfl
    rcases o2 with _ | ⟨c2, cw2⟩; · rfl
    rcases o3 with _ | ⟨c3, cw3⟩; · rfl
    rfl

/-- Deterministic evaluation of `detachedRunHash` under fixed `base`. -/
private noncomputable def evalDetHash {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) :
    OracleComp HashSpec α → DetState → α × DetState :=
  OracleComp.construct
    (fun a st => (a, st))
    (fun q _ recur st =>
      match allowedAns ω st q with
      | some ans => recur ans st
      | none => recur (base q) (recordBadDet ω st q (base q)))

private theorem simulateQ_fixed_detachedRunHash {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (p : OracleComp HashSpec α) (st : DetState) :
    simulateQ (fixed base) (detachedRunHash ω p st) = pure (evalDetHash ω base p st) := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp [detachedRunHash, evalDetHash]
  | query_bind q k ih =>
    change simulateQ (fixed base) (detachedQuery ω st q >>= fun r => detachedRunHash ω (k r.1) r.2) = _
    unfold detachedQuery
    cases hal : allowedAns ω st q with
    | some ans =>
      simp only [pure_bind, ih ans st]
      simp [evalDetHash, hal]
    | none =>
      simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_query, fixed]
      rw [ih (base q) (recordBadDet ω st q (base q))]
      simp [evalDetHash, hal]

private theorem evalDetHash_query_bind {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (q : Query) (k : BitVec 256 → OracleComp HashSpec α) (st : DetState) :
    evalDetHash ω base ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) st =
      match allowedAns ω st q with
      | some ans => evalDetHash ω base (k ans) st
      | none => evalDetHash ω base (k (base q)) (recordBadDet ω st q (base q)) := by
  simp [evalDetHash]

private theorem allowedAns_congr {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    {st1 st2 : DetState} (hsd : st1.sd = st2.sd) (hsw : st1.sw = st2.sw)
    (hsm : st1.signedMsgs = st2.signedMsgs) (q : Query) :
    allowedAns ω st1 q = allowedAns ω st2 q := by
  cases st1; cases st2; dsimp only at hsd hsw hsm; subst hsd hsw hsm; rfl

private theorem recordBadDet_badNow_false {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (q : Query) (y : BitVec 256)
    (h : (recordBadDet ω st q y).badNow = false) : st.badNow = false := by
  unfold recordBadDet at h
  by_cases hs : q ∈ st.seenCase2
  · rwa [if_pos hs] at h
  · rw [if_neg hs] at h; dsimp only at h
    cases h0 : frame q with
    | some p => rw [h0] at h; exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp h).1).1
    | none =>
      rw [h0] at h; dsimp only at h
      split_ifs at h
      · exact (Bool.or_eq_false_iff.mp h).1
      · exact (Bool.or_eq_false_iff.mp h).1
      · cases h3 : hMsgFrame q with
        | some p => rw [h3] at h; exact (Bool.or_eq_false_iff.mp h).1
        | none =>
          rw [h3] at h; dsimp only at h
          cases h4 : wotsFrame q with
          | some p => rw [h4] at h; exact (Bool.or_eq_false_iff.mp h).1
          | none => rw [h4] at h; exact h

private theorem evalDetHash_spec {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (p : OracleComp HashSpec α) :
    ∀ st, DetInv ω st → BadInv ω base st →
      let r := evalDetHash ω base p st
      DetInv ω r.2 ∧ BadInv ω base r.2 ∧
      r.2.sd = st.sd ∧ r.2.sw = st.sw ∧ r.2.signedMsgs = st.signedMsgs ∧ r.2.log = st.log ∧
      (r.2.badNow = false →
        r.1 = evalWithAnswerFn (fullOverlay base ω) p ∧
        ∀ q ∈ queriedOn (fullOverlay base ω) p,
          allowedAns ω st q = some (fullOverlay base ω q) ∨ q ∈ r.2.seenCase2) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro st hdi hbi
    refine ⟨hdi, hbi, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, fun q hq => by simp [queriedOn] at hq⟩⟩
  | query_bind q k ih =>
    intro st hdi hbi
    dsimp only
    rw [evalDetHash_query_bind]
    cases hal : allowedAns ω st q with
    | some ans =>
      have hfo : fullOverlay base ω q = ans := allowedAns_eq_fullOverlay ω base st hal
      obtain ⟨hdi', hbi', hsd, hsw, hsm, hlg, hgood⟩ := ih ans st hdi hbi
      refine ⟨hdi', hbi', hsd, hsw, hsm, hlg, fun hnb => ?_⟩
      obtain ⟨hval, hqs⟩ := hgood hnb
      refine ⟨by change _ = evalWithAnswerFn (fullOverlay base ω) (k (fullOverlay base ω q)); rw [hfo]; exact hval,
        fun q' hq' => ?_⟩
      change q' ∈ q :: queriedOn (fullOverlay base ω) (k (fullOverlay base ω q)) at hq'
      rcases List.mem_cons.mp hq' with rfl | hrest
      · exact Or.inl (by rw [hfo]; exact hal)
      · rw [hfo] at hrest; exact hqs q' hrest
    | none =>
      obtain ⟨hstep, hbi1, hsd1, hsw1, hsm1, hlg1⟩ := recordBadDet_step ω base st hbi q hal
      set st1 := recordBadDet ω st q (base q)
      have hdi1 : DetInv ω st1 := ⟨hsd1 ▸ hsw1 ▸ hdi.hcons, hsw1 ▸ hdi.hswRaw, hsm1 ▸ hlg1 ▸ hdi.hmsgs⟩
      obtain ⟨hdi2, hbi2, hsd2, hsw2, hsm2, hlg2, hgood2⟩ := ih (base q) st1 hdi1 hbi1
      have hqSeen1 : q ∈ st1.seenCase2 := by
        dsimp only [st1]; unfold recordBadDet
        by_cases hs : q ∈ st.seenCase2
        · rw [if_pos hs]; exact hs
        · rw [if_neg hs]; dsimp only
          cases frame q with
          | some _ => exact List.mem_cons_self
          | none =>
            split_ifs
            · exact List.mem_cons_self
            · exact List.mem_cons_self
            · cases hMsgFrame q with
              | some _ => exact List.mem_cons_self
              | none =>
                cases wotsFrame q with
                | some _ => exact List.mem_cons_self
                | none => exact List.mem_cons_self
      have hseenMono : ∀ x ∈ st1.seenCase2, x ∈ (evalDetHash ω base (k (base q)) st1).2.seenCase2 := by
        -- Monotonicity of seenCase2 along evalDetHash
        have hmono : ∀ {β : Type} (p' : OracleComp HashSpec β) (s0 : DetState) (x : Query),
            x ∈ s0.seenCase2 → x ∈ (evalDetHash ω base p' s0).2.seenCase2 := by
          intro β p'
          induction p' using OracleComp.inductionOn with
          | pure _ => intro _ _ hx; exact hx
          | query_bind q0 k0 ih0 =>
            intro s0 x hx
            rw [evalDetHash_query_bind]
            cases allowedAns ω s0 q0 with
            | some a => exact ih0 a s0 x hx
            | none =>
              apply ih0 (base q0) (recordBadDet ω s0 q0 (base q0)) x
              unfold recordBadDet
              by_cases hs : q0 ∈ s0.seenCase2
              · rw [if_pos hs]; exact hx
              · rw [if_neg hs]; dsimp only
                cases frame q0 with
                | some _ => exact List.mem_cons_of_mem _ hx
                | none =>
                  split_ifs
                  · exact List.mem_cons_of_mem _ hx
                  · exact List.mem_cons_of_mem _ hx
                  · cases hMsgFrame q0 with
                    | some _ => exact List.mem_cons_of_mem _ hx
                    | none =>
                      cases wotsFrame q0 with
                      | some _ => exact List.mem_cons_of_mem _ hx
                      | none => exact List.mem_cons_of_mem _ hx
        exact hmono (k (base q)) st1
      have hbadMono : ∀ {β : Type} (p' : OracleComp HashSpec β) (s0 : DetState),
          (evalDetHash ω base p' s0).2.badNow = false → s0.badNow = false := by
        intro β p'
        induction p' using OracleComp.inductionOn with
        | pure _ => intro _ h; exact h
        | query_bind q0 k0 ih0 =>
          intro s0 h
          rw [evalDetHash_query_bind] at h
          cases hal0 : allowedAns ω s0 q0 with
          | some a => rw [hal0] at h; exact ih0 a s0 h
          | none =>
            rw [hal0] at h
            have h1 := ih0 (base q0) (recordBadDet ω s0 q0 (base q0)) h
            exact recordBadDet_badNow_false ω s0 q0 (base q0) h1
      refine ⟨hdi2, hbi2, hsd2.trans hsd1, hsw2.trans hsw1, hsm2.trans hsm1, hlg2.trans hlg1, fun hnb2 => ?_⟩
      have hnb1 : st1.badNow = false := hbadMono (k (base q)) st1 hnb2
      have hfo : fullOverlay base ω q = base q := (hstep hnb1).2
      obtain ⟨hval, hqs⟩ := hgood2 hnb2
      refine ⟨by change _ = evalWithAnswerFn (fullOverlay base ω) (k (fullOverlay base ω q)); rw [hfo]; exact hval,
        fun q' hq' => ?_⟩
      change q' ∈ q :: queriedOn (fullOverlay base ω) (k (fullOverlay base ω q)) at hq'
      rcases List.mem_cons.mp hq' with hEq | hrest
      · rw [hEq]; exact Or.inr (hseenMono q hqSeen1)
      · rw [hfo] at hrest
        rcases hqs q' hrest with hal' | hs'
        · exact Or.inl ((allowedAns_congr ω hsd1 hsw1 hsm1 q').symm.trans hal')
        · exact Or.inr hs'

private theorem verify_false_of_finalBad_false (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (st1 : DetState) (hdi1 : DetInv ω st1) (hbi1 : BadInv ω base st1)
    (forgery : Forgery bgs4Sizes) (remAfter : Nat)
    (hnotLog : ¬ st1.log.Contains forgery.message forgery.signature)
    (hfb : finalBad (evalDetHash ω base
      (cut (fun _ => 1) (verifyIdeal (forgery.message, nodeLo (ω.v.nv topRootSite), forgery.signature)) remAfter) st1).2 = false) :
    evalWithAnswerFn (fullOverlay base ω)
      (verifyTrimmed idealProgram (nodeLo (ω.v.nv topRootSite)) st1.log forgery remAfter) = false := by
  set h := fullOverlay base ω
  set pk := nodeLo (ω.v.nv topRootSite)
  set cutV := cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter
  obtain ⟨hdi2, hbi2, hsd2, hsw2, hsm2, hlg2, hgood2⟩ := evalDetHash_spec ω base cutV st1 hdi1 hbi1
  set st2 := (evalDetHash ω base cutV st1).2
  unfold finalBad at hfb
  have hnb2 : st2.badNow = false := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hfb).1).1
  have htag3F : st2.tag3Ans.any (fun y => decide (hMsgCovered st2.sd y)) = false :=
    (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hfb).1).2
  have htag4F : st2.tag4Ans.any (fun p => match st2.sw p.1 with | some (_, cw0) => decide (decodeWots p.1.l.val p.2 = some cw0) | none => false) = false :=
    (Bool.or_eq_false_iff.mp hfb).2
  obtain ⟨_, hQcut⟩ := hgood2 hnb2
  unfold verifyTrimmed
  rw [evalWithAnswerFn_bind]
  change evalWithAnswerFn h (match evalWithAnswerFn h cutV with
    | some (some ()) => pure (decide (¬ st1.log.Contains forgery.message forgery.signature))
    | _ => pure false) = false
  cases hcut : evalWithAnswerFn h cutV with
  | none => rfl
  | some ou =>
    cases ou with
    | none => rfl
    | some u =>
      cases u
      exfalso
      obtain ⟨hver, hqSub⟩ := eval_cut_some_eq h (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter (some ()) hcut
      have hlogHas : st2.log.Contains forgery.message forgery.signature := by
        apply no_forgery_when_good (h_real := h) (sk := ω.sk) (v := ω.v) (sd := st2.sd) (sw := st2.sw)
          (fullOverlay_agrees base ω) hdi2.hcons
          (fun w ctr0 cw0 hw => by
          have hkEq : htMaxCtr w.l.val = htSearchCap M_WOTS w.l.val := (htSearchCap_M_WOTS w.l.val w.l.isLt).symm
          have hev := eval_searchLoop_eq_firstSome (fullOverlay base ω)
            (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (ω.v.nv (honestMsgSite w)))
            (decodeWots w.l.val) (htSearchCap M_WOTS w.l.val) 0
            (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w))
            (fun c hc => by rw [Nat.zero_add]; exact fullOverlay_wireHWots M_WOTS_le_pow24 base ω w c hc)
          rw [hkEq, hev]
          have hraw := hdi2.hswRaw w ctr0 cw0 hw
          rw [hraw]; simp)
          hver
          (fun q => allowedAns ω st1 q = some (h q) ∨ q ∈ st2.seenCase2)
          (fun q hq => hQcut q (hqSub q hq))
        · -- hCirc
          intro q s xs hQv hfr hmatch
          rcases hQv with hal | hseen
          · classical
            unfold allowedAns at hal; rw [hfr] at hal; dsimp only at hal
            split_ifs at hal with hcond
            exact ⟨hcond.1, fun u hu => hsd2.symm ▸ hsw2.symm ▸ hcond.2 u hu⟩
          · obtain ⟨hfo, hnoMatch, _, _⟩ := hbi2 hnb2 q hseen
            change h q = base q at hfo
            rw [hfo] at hmatch
            exact absurd hmatch (hnoMatch s xs hfr)
        · -- hWots
          intro q w c nd ctr0 cw0 hQv hwf hsw hdec
          rcases hQv with hal | hseen
          · classical
            unfold allowedAns at hal
            have htag : queryTag q = TAG_H_WOTS := queryTag_of_wotsFrame hwf
            have h0 : frame q = none := by
              cases hf : frame q with | none => rfl | some r =>
                have := queryTag_eq_zero_of_frame hf; rw [htag] at this; simp [TAG_H_WOTS, TAG_CIRCUIT] at this
            have h3 : hMsgFrame q = none := by
              cases hm : hMsgFrame q with | none => rfl | some r =>
                have := queryTag_of_hMsgFrame hm; rw [htag] at this; simp [TAG_H_WOTS, TAG_H_MSG] at this
            rw [h0, h3, hwf] at hal; dsimp only at hal
            split_ifs at hal with hcond
            injection hal with hans
            have hdec' : decodeWots w.l.val (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w) ⟨c, hcond.2.2.1⟩) = some cw0 := by
              change decodeWots w.l.val (ω.wotsRaw w ⟨c, lt_of_lt_of_le hcond.2.2.1 (htSearchCap_le M_WOTS w.l.val)⟩) = some cw0
              rwa [hans]
            have hf1 := firstSome_eq_of_inSearchPrefix_some (decodeWots w.l.val) (htSearchCap M_WOTS w.l.val)
              (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w)) c cw0 hcond.2.2 hdec'
            have hf2 := hdi2.hswRaw w ctr0 cw0 hsw
            rw [hf1] at hf2; injection hf2 with hp
            rcases Prod.mk.inj hp with ⟨hcEq, _⟩
            have hc24 : ctr0 < 2 ^ 24 :=
              lt_of_lt_of_le (lt_of_lt_of_le (hcEq ▸ hcond.2.2.1) (htSearchCap_le M_WOTS w.l.val)) M_WOTS_le_pow24
            exact ⟨by rw [hcEq, Nat.mod_eq_of_lt hc24], hcond.2.1⟩
          · exfalso
            obtain ⟨hfo, _, _, hmem4⟩ := hbi2 hnb2 q hseen
            change h q = base q at hfo
            rw [hfo] at hdec
            have hmem := hmem4 w c nd hwf
            have hall := List.any_eq_false.mp htag4F (w, base q) hmem
            simp only [hsw, hdec, decide_true] at hall; exact hall trivial
        · -- hMsg
          intro q c r m gd hQv hmf hdec hcov
          rcases hQv with hal | hseen
          · classical
            unfold allowedAns at hal
            have htag : queryTag q = TAG_H_MSG := queryTag_of_hMsgFrame hmf
            have h0 : frame q = none := by
              cases hf : frame q with | none => rfl | some rr =>
                have := queryTag_eq_zero_of_frame hf; rw [htag] at this; simp [TAG_H_MSG, TAG_CIRCUIT] at this
            rw [h0, hmf] at hal; dsimp only at hal
            split_ifs at hal with hcond
            injection hal with hans
            have hdec' : decodeHMsg (ω.ftsRaw m ⟨c, hcond.2.2.1⟩) = some gd := by rwa [hans]
            have hf1 := firstSome_eq_of_inSearchPrefix_some decodeHMsg M_FTS (ω.ftsRaw m) c gd hcond.2.2 hdec'
            obtain ⟨sig', hl', hs'⟩ := hdi2.hmsgs m (hsm2.symm ▸ hcond.1)
            refine ⟨sig', hl', (eval_signIdeal_fullOverlay base ω m).trans hs', ?_, gd, ?_⟩
            · rw [hcond.2.1]; change ω.rLo m = ((fullOverlay base ω) (wirePrfMsg (skPrfOf ω.sk) m)).extractLsb' 0 128
              rw [fullOverlay_wirePrfMsg, extractLo_combinePrfAns]
            · rw [hcond.2.1]
              exact (eval_searchLoop_fts_fullOverlay M_FTS_lt_pow32 base ω m).trans hf1
          · exfalso
            obtain ⟨hfo, _, hmem3, _⟩ := hbi2 hnb2 q hseen
            change h q = base q at hfo
            rw [hfo] at hdec
            have hmem := hmem3 c r m hmf
            have hall := List.any_eq_false.mp htag3F (base q) hmem
            have hmc : hMsgCovered st2.sd (base q) := by unfold hMsgCovered; rw [hdec]; exact hcov
            simp only [hmc, decide_true] at hall; exact hall trivial
      rw [hlg2] at hlogHas
      exact hnotLog hlogHas

private theorem fixed_interact_real_le_detached {α : Type} {mFts mWots : Nat}
    (programs : Programs bgs4Sizes) (ω : FullSecrets mFts mWots) (base : Hash)
    (hsignEq : ∀ msg, evalWithAnswerFn (fullOverlay base ω) (programs .sign (ω.sk, msg)) = signFromSecrets ω msg)
    (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem st, DetInv ω st → BadInv ω base st →
      ∀ (kReal : Option (α × SigningLog bgs4Sizes × Nat) → ProbComp Bool)
        (kDet : Option (α × Nat) × DetState → ProbComp Bool),
      (∀ res st', DetInv ω st' → BadInv ω base st' →
        (st'.badNow = false → Pr[= true | kReal (res.map fun x => (x.1, st'.log, x.2))] ≤ Pr[= true | kDet (res, st')]) ∧
        (st'.badNow = true → Pr[= true | kDet (res, st')] = 1)) →
      Pr[= true | simulateQ (fixed (fullOverlay base ω)) (interactTrimmed programs ω.sk p rem srem st.log) >>= kReal] ≤
      Pr[= true | simulateQ (fixed base) (detachedInteract ω p rem srem st) >>= kDet] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st hdi hbi kReal kDet hk
    rw [interactTrimmed_pure, detachedInteract_pure]
    simp only [simulateQ_pure, pure_bind]
    by_cases hnb : st.badNow = false
    · exact (hk (some (a, rem)) st hdi hbi).1 hnb
    · have hbt : st.badNow = true := by cases h : st.badNow <;> simp [h] at hnb ⊢
      rw [(hk (some (a, rem)) st hdi hbi).2 hbt]; exact probOutput_le_one
  | query_bind q k ih =>
    intro rem srem st hdi hbi kReal kDet hk
    rw [interactTrimmed_query, detachedInteract_query]
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        dsimp only
        rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
        simp only [fixed, bind_assoc]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (ih x rem srem st hdi hbi kReal kDet hk)
      | inr hq =>
        dsimp only
        by_cases h0 : rem = 0
        · rw [if_pos h0, if_pos h0, simulateQ_pure, simulateQ_pure, pure_bind, pure_bind]
          by_cases hnb : st.badNow = false
          · exact (hk none st hdi hbi).1 hnb
          · have hbt : st.badNow = true := by cases h : st.badNow <;> simp [h] at hnb ⊢
            rw [(hk none st hdi hbi).2 hbt]; exact probOutput_le_one
        · rw [if_neg h0, if_neg h0, simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
          simp only [fixed, pure_bind]
          unfold detachedQuery
          cases hal : allowedAns ω st hq with
          | some ans =>
            have hfo := allowedAns_eq_fullOverlay ω base st hal
            rw [hfo, simulateQ_pure, pure_bind]
            exact ih ans (rem - 1) srem st hdi hbi kReal kDet hk
          | none =>
            simp only [simulateQ_bind, simulateQ_spec_query, fixed, simulateQ_pure, pure_bind]
            obtain ⟨hstep, hbi1, hsd1, hsw1, hsm1, hlg1⟩ := recordBadDet_step ω base st hbi hq hal
            set st1 := recordBadDet ω st hq (base hq)
            have hdi1 : DetInv ω st1 := ⟨hsd1 ▸ hsw1 ▸ hdi.hcons, hsw1 ▸ hdi.hswRaw, hsm1 ▸ hlg1 ▸ hdi.hmsgs⟩
            by_cases hnb1 : st1.badNow = false
            · have hfo : fullOverlay base ω hq = base hq := (hstep hnb1).2
              rw [hfo, ← hlg1]
              exact ih (base hq) (rem - 1) srem st1 hdi1 hbi1 kReal kDet hk
            · have hbt1 : st1.badNow = true := by cases h : st1.badNow <;> simp [h] at hnb1 ⊢
              -- Once st1.badNow = true, detachedInteract ALWAYS finishes with badNow = true, so RHS = 1!
              have hbadStay : ∀ {β : Type} (p' : OracleComp (World + SigningSpec bgs4Sizes) β)
                  (r0 s0 : Nat) (s : DetState), DetInv ω s → BadInv ω base s → s.badNow = true →
                  ∀ r' ∈ support (simulateQ (fixed base) (detachedInteract ω p' r0 s0 s)),
                    DetInv ω r'.2 ∧ BadInv ω base r'.2 ∧ r'.2.badNow = true := by
                intro β p'
                induction p' using OracleComp.inductionOn with
                | pure a =>
                  intro r0 s0 s hdi0 hbi0 hbt0 r' hr'
                  rw [detachedInteract_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr'
                  subst hr'; exact ⟨hdi0, hbi0, hbt0⟩
                | query_bind q0 k0 ih0 =>
                  intro r0 s0 s hdi0 hbi0 hbt0 r' hr'
                  rw [detachedInteract_query] at hr'
                  cases q0 with
                  | inl qW0 =>
                    cases qW0 with
                    | inl coin0 =>
                      dsimp only at hr'
                      rw [simulateQ_bind, simulateQ_spec_query] at hr'
                      simp only [fixed] at hr'
                      rw [mem_support_bind_iff] at hr'; rcases hr' with ⟨x, _, hkx⟩
                      exact ih0 x r0 s0 s hdi0 hbi0 hbt0 r' hkx
                    | inr hq0 =>
                      dsimp only at hr'
                      by_cases hr0 : r0 = 0
                      · rw [if_pos hr0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr'
                        subst hr'; exact ⟨hdi0, hbi0, hbt0⟩
                      · rw [if_neg hr0, simulateQ_bind] at hr'
                        unfold detachedQuery at hr'
                        cases hal0 : allowedAns ω s hq0 with
                        | some a0 =>
                          rw [hal0, simulateQ_pure, pure_bind] at hr'
                          exact ih0 a0 (r0 - 1) s0 s hdi0 hbi0 hbt0 r' hr'
                        | none =>
                          rw [hal0] at hr'
                          simp only [simulateQ_bind, simulateQ_spec_query, fixed, simulateQ_pure, pure_bind] at hr'
                          obtain ⟨hs0', hbi0', hsd0', hsw0', hsm0', hlg0'⟩ := recordBadDet_step ω base s hbi0 hq0 hal0
                          have hdi0' : DetInv ω (recordBadDet ω s hq0 (base hq0)) :=
                            ⟨hsd0' ▸ hsw0' ▸ hdi0.hcons, hsw0' ▸ hdi0.hswRaw, hsm0' ▸ hlg0' ▸ hdi0.hmsgs⟩
                          have hbt0' : (recordBadDet ω s hq0 (base hq0)).badNow = true := by
                            cases hb : (recordBadDet ω s hq0 (base hq0)).badNow
                            · exact absurd (hs0' hb).1 (by rw [hbt0]; decide)
                            · rfl
                          exact ih0 (base hq0) (r0 - 1) s0 _ hdi0' hbi0' hbt0' r' hr'
                  | inr msg0 =>
                    dsimp only at hr'
                    by_cases hr0 : r0 = 0 ∨ s0 = 0
                    · rw [if_pos hr0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr'
                      subst hr'; exact ⟨hdi0, hbi0, hbt0⟩
                    · rw [if_neg hr0] at hr'
                      obtain ⟨hdi0', hbi0', _⟩ := detInv_signStepDet ω base s hdi0 hbi0 msg0
                      have hbt0' : (signStepDet ω s msg0).2.badNow = true := by
                        rw [signStepDet_badNow]; exact hbt0
                      exact ih0 _ (r0 - 1) (s0 - 1) _ hdi0' hbi0' hbt0' r' hr'
              have hrhsOne : Pr[= true | simulateQ (fixed base) (detachedInteract ω (k (base hq)) (rem - 1) srem st1) >>= kDet] = 1 := by
                rw [probOutput_bind_eq_tsum]
                have hpt : ∀ r', Pr[= r' | simulateQ (fixed base) (detachedInteract ω (k (base hq)) (rem - 1) srem st1)] * Pr[= true | kDet r'] =
                    Pr[= r' | simulateQ (fixed base) (detachedInteract ω (k (base hq)) (rem - 1) srem st1)] := by
                  intro r'
                  by_cases hr' : r' ∈ support (simulateQ (fixed base) (detachedInteract ω (k (base hq)) (rem - 1) srem st1))
                  · obtain ⟨hdi', hbi', hbt'⟩ := hbadStay (k (base hq)) (rem - 1) srem st1 hdi1 hbi1 hbt1 r' hr'
                    rw [(hk r'.1 r'.2 hdi' hbi').2 hbt', mul_one]
                  · rw [probOutput_eq_zero _ r' hr', zero_mul]
                simp_rw [hpt]
                exact tsum_probOutput_of_probFailure_zero _ (by simp)
              rw [hrhsOne]; exact probOutput_le_one
    | inr msg =>
      dsimp only
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [if_pos h0, if_pos h0, simulateQ_pure, simulateQ_pure, pure_bind, pure_bind]
        by_cases hnb : st.badNow = false
        · exact (hk none st hdi hbi).1 hnb
        · have hbt : st.badNow = true := by cases h : st.badNow <;> simp [h] at hnb ⊢
          rw [(hk none st hdi hbi).2 hbt]; exact probOutput_le_one
      · rw [if_neg h0, if_neg h0, simulateQ_bind, simulateQ_fixed_liftM, pure_bind]
        rw [hsignEq msg]
        obtain ⟨hdi1, hbi1, hlg1⟩ := detInv_signStepDet ω base st hdi hbi msg
        rw [← hlg1, ← signStepDet_fst ω st msg]
        exact ih (signStepDet ω st msg).1 (rem - 1) (srem - 1) (signStepDet ω st msg).2 hdi1 hbi1 kReal kDet hk

private theorem fixed_realOnSecrets_le_detached_aux {mFts mWots : Nat}
    (programs : Programs bgs4Sizes) (ω : FullSecrets mFts mWots) (base : Hash)
    (Q : Nat) (adv : Adversary bgs4Sizes)
    (hkg : evalWithAnswerFn (fullOverlay base ω) (programs .keygen ω.sk) = some (nodeLo (ω.v.nv topRootSite)))
    (hsignEq : ∀ msg, evalWithAnswerFn (fullOverlay base ω) (programs .sign (ω.sk, msg)) = signFromSecrets ω msg)
    (hverFalse : ∀ (st1 : DetState), DetInv ω st1 → BadInv ω base st1 →
      ∀ (forgery : Forgery bgs4Sizes) (remAfter : Nat),
        ¬ st1.log.Contains forgery.message forgery.signature →
        finalBad (evalDetHash ω base
          (cut (fun _ => 1) (verifyIdeal (forgery.message, nodeLo (ω.v.nv topRootSite), forgery.signature)) remAfter) st1).2 = false →
        evalWithAnswerFn (fullOverlay base ω)
          (verifyTrimmed programs (nodeLo (ω.v.nv topRootSite)) st1.log forgery remAfter) = false) :
    Pr[= true | simulateQ (fixed (fullOverlay base ω)) (gameTrimmedWithSk programs Q adv ω.sk)] ≤
    Pr[= true | simulateQ (fixed base) (detachedGame ω Q adv)] := by
  unfold gameTrimmedWithSk detachedGame
  rw [simulateQ_bind, simulateQ_fixed_liftM, pure_bind]
  rw [hkg]; dsimp only
  rw [simulateQ_bind, simulateQ_bind]
  set pk := nodeLo (ω.v.nv topRootSite)
  apply fixed_interact_real_le_detached programs ω base hsignEq (adv pk) Q (min Q LIFETIME) initDetState (detInv_init ω) (badInv_init ω base)
  intro res st' hdi' hbi'
  constructor
  · intro hnb'
    cases res with
    | none => simp
    | some p =>
      rcases p with ⟨osig, remAfter⟩
      cases osig with
      | none => simp
      | some forgery =>
        simp only [Option.map_some]
        rw [simulateQ_fixed_liftM]
        by_cases hlog : st'.log.Contains forgery.message forgery.signature
        · rw [if_pos hlog, simulateQ_pure]
          unfold verifyTrimmed; rw [evalWithAnswerFn_bind]
          generalize hvComp : cut (fun _ => 1) (programs .verify (forgery.message, pk, forgery.signature)) remAfter = vCut
          have hvf : evalWithAnswerFn (fullOverlay base ω) (match evalWithAnswerFn (fullOverlay base ω) vCut with
              | some (some ()) => pure (decide (¬ st'.log.Contains forgery.message forgery.signature))
              | _ => pure false) = false := by
            cases evalWithAnswerFn (fullOverlay base ω) vCut with
            | none => rfl
            | some ou => cases ou with | none => rfl | some u => cases u; simp [hlog]
          rw [hvf]; simp
        · rw [if_neg hlog, simulateQ_bind, simulateQ_fixed_detachedRunHash, pure_bind, simulateQ_pure]
          by_cases hfb : finalBad (evalDetHash ω base
              (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st').2 = true
          · rw [hfb]; simp only [probOutput_pure, ↓reduceIte]; split_ifs <;> simp
          · have hfbF : finalBad (evalDetHash ω base
                (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st').2 = false := by
              cases h : finalBad _ <;> simp [h] at hfb ⊢
            have hvf := hverFalse st' hdi' hbi' forgery remAfter hlog hfbF
            rw [hvf]; simp
  · intro hbt'
    cases res with
    | none => simp [finalBad, hbt']
    | some p =>
      rcases p with ⟨osig, remAfter⟩
      cases osig with
      | none => simp [finalBad, hbt']
      | some forgery =>
        dsimp only
        by_cases hlog : st'.log.Contains forgery.message forgery.signature
        · rw [if_pos hlog, simulateQ_pure]; simp [finalBad, hbt']
        · rw [if_neg hlog, simulateQ_bind, simulateQ_fixed_detachedRunHash, pure_bind, simulateQ_pure]
          have hstay : (evalDetHash ω base
              (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st').2.badNow = true := by
            have hmono : ∀ {β : Type} (p' : OracleComp HashSpec β) (s0 : DetState),
                s0.badNow = true → (evalDetHash ω base p' s0).2.badNow = true := by
              intro β p'
              induction p' using OracleComp.inductionOn with
              | pure _ => intro _ h; exact h
              | query_bind q0 k0 ih0 =>
                intro s0 h
                rw [evalDetHash_query_bind]
                cases allowedAns ω s0 q0 with
                | some a => exact ih0 a s0 h
                | none =>
                  apply ih0 (base q0)
                  unfold recordBadDet
                  by_cases hs : q0 ∈ s0.seenCase2
                  · rw [if_pos hs]; exact h
                  · rw [if_neg hs]; dsimp only
                    cases frame q0 with
                    | some _ => simp [h]
                    | none =>
                      split_ifs
                      · simp [h]
                      · simp [h]
                      · cases hMsgFrame q0 with
                        | some _ => simp [h]
                        | none =>
                          cases wotsFrame q0 with
                          | some _ => simp [h]
                          | none => exact h
            exact hmono _ st' hbt'
          simp [finalBad, hstay]

private theorem fixed_realOnSecrets_le_detached (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (Q : Nat) (adv : Adversary bgs4Sizes) :
    Pr[= true | simulateQ (fixed (fullOverlay base ω)) (gameTrimmedWithSk idealProgram Q adv ω.sk)] ≤
    Pr[= true | simulateQ (fixed base) (detachedGame ω Q adv)] :=
  fixed_realOnSecrets_le_detached_aux idealProgram ω base Q adv
    (eval_keygenIdeal_fullOverlay base ω)
    (eval_signIdeal_fullOverlay base ω)
    (verify_false_of_finalBad_false ω base)

/-- Step 5b: `gameTrimmed` winning probability is bounded by the shared lazy `detachedGame`
    averaged over `ω ← sampleFullSecrets M_FTS M_WOTS (allDomain Q adv)`. -/
theorem trimmed_le_detached_shared (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] ≤
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] := by
  rw [trimmed_eq_realOnSecrets]
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro ω
  apply mul_le_mul' le_rfl
  have hsh : Pr[= true | (simulateQ shared (detachedGame ω Q adv)).run' ∅] =
      Pr[= true | tableDraw (allDomain Q adv) >>= fun g =>
        simulateQ (fixed (extend (allDomain Q adv) ∅ g)) (detachedGame ω Q adv)] := by
    rw [← probOutput_evalSPMF, shared_eager (detachedGame ω Q adv) (allDomain Q adv)
      (footprint_detachedGame_subset_allDomain ω Q adv) ∅, probOutput_evalSPMF]
  rw [hsh, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro g
  exact mul_le_mul' le_rfl (fixed_realOnSecrets_le_detached ω (extend (allDomain Q adv) ∅ g) Q adv)

/-! ### 5c. Online Blind Simulator and Secret-Lazy Coupling (`detachedGame` ≤ `runBlindGame`) -/

private theorem disclosed_empty_iff (u : Label) :
    Disclosed [] (fun _ => none) u ↔ u = .inr topRootSite := by
  cases u with
  | inl sd =>
    cases sd <;> simp [Disclosed]
  | inr s =>
    cases s <;> simp [Disclosed, topRootSite]

private theorem disclosed_updateSw4_iff {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (gd : GoodDigest)
    (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits)
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some p → p = (ctrs l, cws l))
    (u : Label) :
    Disclosed (gd :: sd) (updateSw4 sw ⟨gd.pos.toNat, gd.pos.isLt⟩ ctrs cws) u ↔
      Disclosed sd sw u ∨ u ∈ sigDisclosedLabels gd cws := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  have hmem := mem_sigDisclosedLabels_iff (gd := gd) (cws := cws) u
  dsimp only at hmem
  rw [hmem]
  have hswUpd : ∀ w, updateSw4 sw pos ctrs cws w =
      if w = wotsLeafOfPos w.l pos then some (ctrs w.l, cws w.l) else sw w := fun _ => rfl
  have hswIsSome : ∀ w, (updateSw4 sw pos ctrs cws w).isSome = true ↔
      (sw w).isSome = true ∨ w = wotsLeafOfPos w.l pos := by
    intro w; rw [hswUpd]
    by_cases hw : w = wotsLeafOfPos w.l pos
    · rw [if_pos hw]; exact ⟨fun _ => Or.inr hw, fun _ => rfl⟩
    · rw [if_neg hw]; exact ⟨Or.inl, fun h => h.elim id fun hc => absurd hc hw⟩
  have hswSome : ∀ w ctr cw, updateSw4 sw pos ctrs cws w = some (ctr, cw) ↔
      sw w = some (ctr, cw) ∨ (w = wotsLeafOfPos w.l pos ∧ ctr = ctrs w.l ∧ cw = cws w.l) := by
    intro w ctr cw; rw [hswUpd]
    by_cases hw : w = wotsLeafOfPos w.l pos
    · rw [if_pos hw]
      constructor
      · intro h; injection h with hp
        exact Or.inr ⟨hw, (Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
      · rintro (hsw | ⟨_, rfl, rfl⟩)
        · have := hagree w.l (ctr, cw) (hw ▸ hsw)
          rw [← this]
        · rfl
    · rw [if_neg hw]
      exact ⟨Or.inl, fun h => h.elim id fun hc => absurd hc.1 hw⟩
  cases u with
  | inl sd' =>
    cases sd' with
    | bgs p s own lf =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, ho, hl, hr⟩
        · exact Or.inr ⟨Fin.ext hp.symm, ho, hl, hr⟩
        · exact Or.inl ⟨gd', hsd', hp, ho, hl, hr⟩
      · rintro (⟨gd', hsd', hp, ho, hl, hr⟩ | ⟨rfl, ho, hl, hr⟩)
        · exact ⟨gd', Or.inr hsd', hp, ho, hl, hr⟩
        · exact ⟨gd, Or.inl rfl, rfl, ho, hl, hr⟩
    | ht l tr lf ci =>
      dsimp only [Disclosed]
      constructor
      · rintro ⟨ctr, cw, hsw, h63⟩
        rcases (hswSome ⟨l, tr, lf⟩ ctr cw).mp hsw with h1 | ⟨hw, rfl, rfl⟩
        · exact Or.inl ⟨ctr, cw, h1, h63⟩
        · exact Or.inr ⟨hw.symm, h63⟩
      · rintro (⟨ctr, cw, hsw, h63⟩ | ⟨hw, h63⟩)
        · exact ⟨ctr, cw, (hswSome ⟨l, tr, lf⟩ ctr cw).mpr (Or.inl hsw), h63⟩
        · exact ⟨ctrs l, cws l, (hswSome ⟨l, tr, lf⟩ (ctrs l) (cws l)).mpr (Or.inr ⟨hw.symm, rfl, rfl⟩), h63⟩
  | inr s =>
    cases s with
    | bgsLeafChain p s own lf step =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, ho, hl, hr⟩
        · exact Or.inr ⟨Fin.ext hp.symm, ho, hl, hr⟩
        · exact Or.inl ⟨gd', hsd', hp, ho, hl, hr⟩
      · rintro (⟨gd', hsd', hp, ho, hl, hr⟩ | ⟨rfl, ho, hl, hr⟩)
        · exact ⟨gd', Or.inr hsd', hp, ho, hl, hr⟩
        · exact ⟨gd, Or.inl rfl, rfl, ho, hl, hr⟩
    | bgsLeaf p s own lf =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, ho, hl⟩
        · exact Or.inr ⟨Fin.ext hp.symm, ho, hl⟩
        · exact Or.inl ⟨gd', hsd', hp, ho, hl⟩
      · rintro (⟨gd', hsd', hp, ho, hl⟩ | ⟨rfl, ho, hl⟩)
        · exact ⟨gd', Or.inr hsd', hp, ho, hl⟩
        · exact ⟨gd, Or.inl rfl, rfl, ho, hl⟩
    | bgsEdgeChain p s own d nodeIdx step =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, ho, hc⟩
        · exact Or.inr ⟨Fin.ext hp.symm, ho, hc⟩
        · exact Or.inl ⟨gd', hsd', hp, ho, hc⟩
      · rintro (⟨gd', hsd', hp, ho, hc⟩ | ⟨rfl, ho, hc⟩)
        · exact ⟨gd', Or.inr hsd', hp, ho, hc⟩
        · exact ⟨gd, Or.inl rfl, rfl, ho, hc⟩
    | bgsNode p s own d nodeIdx =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, hc⟩
        · exact Or.inr ⟨Fin.ext hp.symm, hc⟩
        · exact Or.inl ⟨gd', hsd', hp, hc⟩
      · rintro (⟨gd', hsd', hp, hc⟩ | ⟨rfl, hc⟩)
        · exact ⟨gd', Or.inr hsd', hp, hc⟩
        · exact ⟨gd, Or.inl rfl, rfl, hc⟩
    | bgsMerkle p h idx =>
      simp only [Disclosed, List.mem_cons]
      constructor
      · rintro ⟨gd', rfl | hsd', hp, hc⟩
        · exact Or.inr ⟨Fin.ext hp.symm, hc⟩
        · exact Or.inl ⟨gd', hsd', hp, hc⟩
      · rintro (⟨gd', hsd', hp, hc⟩ | ⟨rfl, hc⟩)
        · exact ⟨gd', Or.inr hsd', hp, hc⟩
        · exact ⟨gd, Or.inl rfl, rfl, hc⟩
    | htF l tr lf ci step =>
      dsimp only [Disclosed]
      constructor
      · rintro ⟨ctr, cw, hsw, hle⟩
        rcases (hswSome ⟨l, tr, lf⟩ ctr cw).mp hsw with h1 | ⟨hw, rfl, rfl⟩
        · exact Or.inl ⟨ctr, cw, h1, hle⟩
        · exact Or.inr ⟨hw.symm, hle⟩
      · rintro (⟨ctr, cw, hsw, hle⟩ | ⟨hw, hle⟩)
        · exact ⟨ctr, cw, (hswSome ⟨l, tr, lf⟩ ctr cw).mpr (Or.inl hsw), hle⟩
        · exact ⟨ctrs l, cws l, (hswSome ⟨l, tr, lf⟩ (ctrs l) (cws l)).mpr (Or.inr ⟨hw.symm, rfl, rfl⟩), hle⟩
    | htLeaf l tr lf =>
      dsimp only [Disclosed]
      constructor
      · rintro ⟨lf', hsw, hc⟩
        rcases (hswIsSome ⟨l, tr, lf'⟩).mp hsw with h1 | hw
        · exact Or.inl ⟨lf', h1, hc⟩
        · have htr : (wotsLeafOfPos l pos).tree = tr := by
            have := congrArg (fun x : WotsLeaf => x.tree.val) hw; exact Fin.ext this.symm
          have hlf : (wotsLeafOfPos l pos).leaf.val = lf'.val :=
            (congrArg (fun x : WotsLeaf => x.leaf.val) hw).symm
          exact Or.inr ⟨htr, hlf ▸ hc⟩
      · rintro (⟨lf', hsw, hc⟩ | ⟨htr, hc⟩)
        · exact ⟨lf', (hswIsSome ⟨l, tr, lf'⟩).mpr (Or.inl hsw), hc⟩
        · refine ⟨(wotsLeafOfPos l pos).leaf, (hswIsSome _).mpr (Or.inr ?_), hc⟩
          unfold wotsLeafOfPos at htr ⊢
          congr 1; exact htr.symm
    | htH l tr h idx =>
      dsimp only [Disclosed]
      constructor
      · rintro (htop | ⟨lf', hsw, hc⟩)
        · exact Or.inl (Or.inl htop)
        · rcases (hswIsSome ⟨l, tr, lf'⟩).mp hsw with h1 | hw
          · exact Or.inl (Or.inr ⟨lf', h1, hc⟩)
          · have htr : (wotsLeafOfPos l pos).tree = tr := by
              have := congrArg (fun x : WotsLeaf => x.tree.val) hw; exact Fin.ext this.symm
            have hlf : (wotsLeafOfPos l pos).leaf.val = lf'.val :=
              (congrArg (fun x : WotsLeaf => x.leaf.val) hw).symm
            exact Or.inr ⟨htr, hlf ▸ hc⟩
      · rintro ((htop | ⟨lf', hsw, hc⟩) | ⟨htr, hc⟩)
        · exact Or.inl htop
        · exact Or.inr ⟨lf', (hswIsSome ⟨l, tr, lf'⟩).mpr (Or.inl hsw), hc⟩
        · refine Or.inr ⟨(wotsLeafOfPos l pos).leaf, (hswIsSome _).mpr (Or.inr ?_), hc⟩
          unfold wotsLeafOfPos at htr ⊢
          congr 1; exact htr.symm

private theorem disclosed_honestMsgSite_of_sw {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    {w : WotsLeaf} (hw : (sw w).isSome = true) :
    Disclosed sd sw (.inr (honestMsgSite w)) := by
  obtain ⟨gd, hmem, hwEq⟩ := hcons.toDigest w hw
  unfold honestMsgSite
  split_ifs with h0
  · simp only [forestRootSite, Disclosed]
    refine ⟨gd, hmem, ?_, Or.inl (Nat.div_eq_of_lt (by simp [BGS_U, BGS_O]))⟩
    have htr : w.tree.val = htTree 0 gd.pos.toNat := by
      have h1 := congrArg (fun x : WotsLeaf => x.tree.val) hwEq
      dsimp only [wotsLeafOfPos] at h1
      exact h1.trans (congrArg (fun a => htTree a gd.pos.toNat) h0)
    have hlf : w.leaf.val = htLeaf 0 gd.pos.toNat := by
      have h1 := congrArg (fun x : WotsLeaf => x.leaf.val) hwEq
      dsimp only [wotsLeafOfPos] at h1
      exact h1.trans (congrArg (fun a => htLeaf a gd.pos.toNat) h0)
    have hdiv := htTree_zero_mul_add_leaf gd.pos.toNat
    rw [htr, hlf]; exact hdiv.symm
  · right
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    let lPrev : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; unfold D_LAYERS at *; omega⟩
    have hprevIs := hcons.ofDigest gd hmem lPrev
    have hltPrev : w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val < 2 ^ htTreeBits lPrev.val := by
      have ht := w.tree.isLt; have hl := w.leaf.isLt
      have h1 : w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val <
          2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val := by nlinarith
      have h2 : htTreeBits lPrev.val = htTreeBits w.l.val + htHeight w.l.val := by
        rcases w with ⟨⟨lv, hlv⟩, _, _⟩; dsimp only at h0; unfold D_LAYERS at hlv
        interval_cases lv <;> simp [lPrev, htTreeBits, htHeight] at h0 ⊢
      rw [h2, pow_add]; exact h1
    have htrEq : (wotsLeafOfPos lPrev pos).tree =
        ⟨w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val, hltPrev⟩ := by
      apply Fin.ext; dsimp only [wotsLeafOfPos, lPrev, pos]
      have hsucc := htTree_succ_mul_add_leaf (w.l.val - 1) (by have := w.l.isLt; unfold D_LAYERS at *; omega) gd.pos.toNat
      rw [show w.l.val - 1 + 1 = w.l.val by omega] at hsucc
      have htr := congrArg (fun x : WotsLeaf => x.tree.val) hwEq
      have hlf := congrArg (fun x : WotsLeaf => x.leaf.val) hwEq
      dsimp only [wotsLeafOfPos] at htr hlf
      rw [htr, hlf]; exact hsucc.symm
    refine ⟨(wotsLeafOfPos lPrev pos).leaf, ?_, Or.inl ?_⟩
    · have hwPrev : (⟨lPrev, ⟨w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val, hltPrev⟩,
          (wotsLeafOfPos lPrev pos).leaf⟩ : WotsLeaf) = wotsLeafOfPos lPrev pos := by
        unfold wotsLeafOfPos at htrEq ⊢
        congr 1; exact htrEq.symm
      rw [hwPrev]; exact hprevIs
    · have hlfLt := (wotsLeafOfPos lPrev pos).leaf.isLt
      have hpos : htHeight lPrev.val - 1 + 1 = htHeight lPrev.val := by
        have := htHeight_pos lPrev.val; omega
      rw [hpos]
      exact Nat.div_eq_of_lt hlfLt

private theorem bgsEdgeLabel_congr_st {pos layer owner depth nodeIdx}
    {st1 st2 : Nat} (h : st1 = st2) (h1 : st1 ≤ bgsCap depth.val) (h2 : st2 ≤ bgsCap depth.val) :
    bgsEdgeLabel pos layer owner depth nodeIdx st1 h1 =
    bgsEdgeLabel pos layer owner depth nodeIdx st2 h2 := by
  subst h; rfl

private theorem bgsLeafLabel_congr_st {pos layer owner lf}
    {st1 st2 : Nat} (h : st1 = st2) (h1 : st1 ≤ bgsCap BGS_L) (h2 : st2 ≤ bgsCap BGS_L) :
    bgsLeafLabel pos layer owner lf st1 h1 =
    bgsLeafLabel pos layer owner lf st2 h2 := by
  subst h; rfl

private theorem canonicalSigNodes_congr {v1 v2 : CircuitVals} {gd : GoodDigest}
    {cws : Fin D_LAYERS → WotsDigits}
    (hag : ∀ u ∈ sigDisclosedLabels gd cws, labelNode v1 u = labelNode v2 u) :
    canonicalSigNodes v1 gd cws = canonicalSigNodes v2 gd cws := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  have hnv : ∀ s, .inr s ∈ sigDisclosedLabels gd cws → siteVal v1 s = siteVal v2 s :=
    fun s hs => hag (.inr s) hs
  funext k
  unfold canonicalSigNodes canonicalSigNodesList
  dsimp only
  congr 1; congr 1
  · unfold canonicalBgsFtsNodes
    congr 1
    · apply List.flatMap_congr; intro k _
      let s : Fin BGS_R := ⟨BGS_R - 1 - k.val, by have := k.isLt; unfold BGS_R at *; omega⟩
      change canonicalBgsLayerNodes v1 gd s = canonicalBgsLayerNodes v2 gd s
      rw [show canonicalBgsLayerNodes v1 gd s =
            bgsSavedNodes v1 ⟨gd.pos.toNat, gd.pos.isLt⟩ s (openOwner gd s) (gd.leaves s) (bgsUnrank (gd.ranks s)) from rfl,
          show canonicalBgsLayerNodes v2 gd s =
            bgsSavedNodes v2 ⟨gd.pos.toNat, gd.pos.isLt⟩ s (openOwner gd s) (gd.leaves s) (bgsUnrank (gd.ranks s)) from rfl]
      unfold bgsSavedNodes bgsSavedEdges
      congr 1
      · apply List.map_congr_left; intro d _
        apply hag; rw [mem_sigDisclosedLabels_iff]
        dsimp only
        have hdlt : d.val < 7 := lt_trans d.isLt (by decide)
        by_cases hst : bgsCap d.val - (bgsUnrank (gd.ranks s) ⟨d.val, hdlt⟩).val = 0
        · rw [bgsEdgeLabel_congr_st hst _ (Nat.zero_le _)]
          simp only [bgsEdgeLabel]
          by_cases h5 : d.val = 5
          · rw [dif_pos h5]
            refine ⟨rfl, rfl, Or.inr ⟨by simp [h5, BGS_L], ?_⟩⟩
            have hcw5 : (bgsUnrank (gd.ranks s) ⟨5, by decide⟩).val = bgsCap 5 := by
              have hd5 : d = ⟨5, by decide⟩ := Fin.ext h5
              subst hd5
              have h5' : (bgsUnrank (gd.ranks s) ⟨5, by decide⟩).val ≤ bgsCap 5 :=
                Codebook.bgsUnrank_cap (gd.ranks s) ⟨5, by decide⟩
              exact Nat.le_antisymm h5' (Nat.le_of_sub_eq_zero hst)
            exact hcw5
          · rw [dif_neg h5]
            refine ⟨rfl, ?_⟩
            have hne0 : (⟨d.val + 1, by have := d.isLt; unfold BGS_L at *; omega⟩ : Fin BGS_L).val ≠ 0 := by
              dsimp only; omega
            rw [if_neg hne0]
            refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
            · simp [BGS_L]
            · have : (bgsUnrank (gd.ranks s) ⟨d.val, hdlt⟩).val ≤ bgsCap d.val := Codebook.bgsUnrank_cap (gd.ranks s) ⟨d.val, hdlt⟩
              have heqf : (⟨d.val + 1 - 1, by have := d.isLt; unfold BGS_L at *; omega⟩ : Fin 7) = ⟨d.val, hdlt⟩ := rfl
              rw [heqf]; exact Nat.le_antisymm this (Nat.le_of_sub_eq_zero hst)
        · obtain ⟨st', hstV⟩ := Nat.exists_eq_succ_of_ne_zero hst
          have hkLe : st' + 1 ≤ bgsCap d.val := by
            have := Nat.sub_le (bgsCap d.val) (bgsUnrank (gd.ranks s) ⟨d.val, hdlt⟩).val; omega
          rw [bgsEdgeLabel_congr_st hstV _ hkLe]
          simp only [bgsEdgeLabel]
          refine ⟨rfl, by simp, Or.inr ⟨by simp [BGS_L], Nat.le_of_eq hstV⟩⟩
      · congr 1
        apply hag; rw [mem_sigDisclosedLabels_iff]
        dsimp only
        have hcap6 : (bgsUnrank (gd.ranks s) ⟨6, by decide⟩).val ≤ bgsCap BGS_L :=
          Codebook.bgsUnrank_cap (gd.ranks s) ⟨6, by decide⟩
        by_cases hst : bgsCap BGS_L - (bgsUnrank (gd.ranks s) ⟨6, by decide⟩).val = 0
        · rw [bgsLeafLabel_congr_st hst _ (Nat.zero_le _)]
          simp only [bgsLeafLabel]
          exact ⟨rfl, by simp, by simp, Nat.le_antisymm hcap6 (Nat.le_of_sub_eq_zero hst)⟩
        · obtain ⟨st', hstV⟩ := Nat.exists_eq_succ_of_ne_zero hst
          have hkLe : st' + 1 ≤ bgsCap BGS_L := by
            have := Nat.sub_le (bgsCap BGS_L) (bgsUnrank (gd.ranks s) ⟨6, by decide⟩).val; omega
          rw [bgsLeafLabel_congr_st hstV _ hkLe]
          simp only [bgsLeafLabel]
          exact ⟨rfl, by simp, by simp, Nat.le_of_eq hstV⟩
    · unfold bgsMerkleAuthPath
      apply List.map_congr_left; intro h _
      rcases h with ⟨hv, hlt⟩
      cases hv with
      | zero =>
        apply hnv; rw [mem_sigDisclosedLabels_iff]
        dsimp only [bgsMerkleSite, bgsOwnerRootSite]
        exact ⟨rfl, ⟨Or.inr ⟨rfl, by simp⟩, rfl⟩⟩
      | succ k' =>
        apply hnv; rw [mem_sigDisclosedLabels_iff]
        dsimp only [bgsMerkleSite]
        exact ⟨rfl, Or.inr ⟨hlt, rfl⟩⟩
  · apply List.flatMap_congr; intro l _
    unfold canonicalHtLayerNodes
    congr 1
    · unfold htSavedChains
      apply List.map_congr_left; intro ci _
      apply hag
      have hcl : ∀ (s : Nat) (hs : s ≤ htW l.val - 1),
          htW l.val - 1 - (cws l ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_23 l.val)⟩).val ≤ s →
          htChainLabel l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf ci s hs ∈ sigDisclosedLabels gd cws := by
        intro s hs hle
        cases s with
        | zero => rw [mem_sigDisclosedLabels_iff]; exact ⟨rfl, by omega⟩
        | succ k => rw [mem_sigDisclosedLabels_iff]; exact ⟨rfl, by dsimp only; omega⟩
      exact hcl _ (Nat.sub_le _ _) le_rfl
    · unfold htAuthPath
      apply List.map_congr_left; intro lvl _
      apply hnv; rw [mem_sigDisclosedLabels_iff]
      rcases lvl with ⟨lv, hlv⟩
      cases lv with
      | zero => simp [htTreeLabel]
      | succ h => simp [htTreeLabel, show h + 1 < htHeight l.val by omega]

/-- Predicate stating that finite domain `D` covers all `Seed`, `Site`, `WotsLeaf`, and `Message`. -/
structure FullDomain (D : Finset Query) : Prop where
  seed : ∀ sd : Seed, sd ∈ listSeed D
  site : ∀ s : Site, s ∈ listSite D
  wots : ∀ w : WotsLeaf, w ∈ listWots D
  msg : ∀ m : Message, m ∈ listMsg D

theorem fullDomain_allDomain (Q : Nat) (adv : Adversary bgs4Sizes) :
    FullDomain (allDomain Q adv) :=
  ⟨mem_listSeed_allDomain Q adv, mem_listSite_allDomain Q adv,
   mem_listWots_allDomain Q adv, mem_listMsg_allDomain Q adv⟩

/-- Pending guesses against currently-unsampled secret values. -/
inductive PendingGuess where
  | skSeed (g : BitVec 128)
  | skPrf (g : BitVec 128)
  | seed (sd : Seed) (g : BitVec 128)
  | site (s : Site) (g : Node)
  | rLo (msg : Message) (g : BitVec 128)
  deriving DecidableEq

/-- Whether a pending guess hits the realized `FullSecrets`. -/
def pendingHit {mFts mWots : Nat} (ω : FullSecrets mFts mWots) : PendingGuess → Bool
  | .skSeed g => decide (g = skSeedOf ω.sk)
  | .skPrf g => decide (g = skPrfOf ω.sk)
  | .seed sd g => decide (g = ω.v.sv sd)
  | .site s g => decide (g = siteVal ω.v s)
  | .rLo msg g => decide (g = ω.rLo msg)

/-- State of the online blind simulator (fully symbolic in `mFts`, `mWots`). -/
structure BlindState (mFts mWots : Nat) where
  svMap : Seed → Option (BitVec 128)
  nvMap : Site → Option Node
  nhMap : Site → Option (BitVec 127)
  rLoMap : Message → Option (BitVec 128)
  ftsMap : Message → Option (Fin mFts → BitVec 256)
  wotsTgtMap : (w : WotsLeaf) → Option (ValidWots w.l.val)
  wotsRawMap : WotsLeaf → Option (Fin mWots → BitVec 256)
  sd : List GoodDigest
  sw : WotsLeaf → Option (Nat × WotsDigits)
  signedMsgs : List Message
  log : SigningLog bgs4Sizes
  cache : QueryCache HashSpec
  tapeRest : List GoodDigest
  badNonTag3 : Bool
  pending : List PendingGuess
  tag3Ans : List (BitVec 256)

/-- Initial blind-simulator state given the public-key root node `topNd` and pre-sampled digest tape. -/
def initBlindState {mFts mWots : Nat} (topNd : Node) (tape : List GoodDigest) :
    BlindState mFts mWots :=
  { svMap := fun _ => none
    nvMap := fun s => if s = topRootSite then some topNd else none
    nhMap := fun _ => none
    rLoMap := fun _ => none
    ftsMap := fun _ => none
    wotsTgtMap := fun _ => none
    wotsRawMap := fun _ => none
    sd := []
    sw := fun _ => none
    signedMsgs := []
    log := []
    cache := ∅
    tapeRest := tape
    badNonTag3 := false
    pending := []
    tag3Ans := [] }

/-- Partial `CircuitVals` read out of `BlindState` (exact on all sampled labels). -/
def partialCircuitVals {mFts mWots : Nat} (st : BlindState mFts mWots) : CircuitVals :=
  { sv := fun sd => (st.svMap sd).getD 0
    nv := fun s => (st.nvMap s).getD 0
    nh := fun s => (st.nhMap s).getD 0 }

/-- Complete partial secrets in `st` using an independent `ωRest : FullSecrets mFts mWots`. -/
noncomputable def extendSecrets {mFts mWots : Nat} (st : BlindState mFts mWots)
    (ωRest : FullSecrets mFts mWots) : FullSecrets mFts mWots :=
  { sk := ωRest.sk
    v :=
      { sv := fun sd => (st.svMap sd).getD (ωRest.v.sv sd)
        nv := fun s => (st.nvMap s).getD (ωRest.v.nv s)
        nh := fun s => (st.nhMap s).getD (ωRest.v.nh s) }
    rLo := fun m => (st.rLoMap m).getD (ωRest.rLo m)
    rHi := ωRest.rHi
    ftsRaw := fun m => (st.ftsMap m).getD (ωRest.ftsRaw m)
    wotsRaw := fun w =>
      match st.wotsRawMap w with
      | some raw => raw
      | none =>
          match st.wotsTgtMap w with
          | some tgt => patchWotsPrefix w mWots (ωRest.wotsRaw w) tgt
          | none => ωRest.wotsRaw w }

/-- Realized bad-event indicator evaluated from `BlindState` and a full realization `ω`. -/
def blindBad {mFts mWots : Nat} (st : BlindState mFts mWots) (ω : FullSecrets mFts mWots) : Bool :=
  st.badNonTag3 ||
  st.tag3Ans.any (fun y => decide (hMsgCovered st.sd y)) ||
  st.pending.any (pendingHit ω)

/-! #### 5c (cont.). Elementary Reveal / Ensure Steps -/

noncomputable def revealSeed {mFts mWots : Nat} (st : BlindState mFts mWots) (sd : Seed) :
    ProbComp (BlindState mFts mWots) :=
  match st.svMap sd with
  | some _ => pure st
  | none => do
      let x ← ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let hit := st.pending.any fun g => match g with
        | .seed sd' v => decide (sd' = sd ∧ v = x)
        | _ => false
      let pend' := st.pending.filter fun g => match g with
        | .seed sd' _ => decide (sd' ≠ sd)
        | _ => true
      pure { st with
        svMap := Function.update st.svMap sd (some x)
        badNonTag3 := st.badNonTag3 || hit
        pending := pend' }

noncomputable def revealSite {mFts mWots : Nat} (st : BlindState mFts mWots) (s : Site) :
    ProbComp (BlindState mFts mWots) :=
  match st.nvMap s with
  | some _ => pure st
  | none => do
      let nd ← ($ᵗ Node : ProbComp Node)
      let hit := st.pending.any fun g => match g with
        | .site s' v => decide (s' = s ∧ v = nz (siteNarrow s) nd)
        | _ => false
      let pend' := st.pending.filter fun g => match g with
        | .site s' _ => decide (s' ≠ s)
        | _ => true
      pure { st with
        nvMap := Function.update st.nvMap s (some nd)
        badNonTag3 := st.badNonTag3 || hit
        pending := pend' }

noncomputable def revealLabel {mFts mWots : Nat} (st : BlindState mFts mWots) :
    Label → ProbComp (BlindState mFts mWots)
  | .inl sd => revealSeed st sd
  | .inr s => revealSite st s

noncomputable def revealLabels {mFts mWots : Nat} (st : BlindState mFts mWots) :
    List Label → ProbComp (BlindState mFts mWots)
  | [] => pure st
  | u :: rest => revealLabel st u >>= fun st' => revealLabels st' rest

noncomputable def revealRLo {mFts mWots : Nat} (st : BlindState mFts mWots) (msg : Message) :
    ProbComp (BitVec 128 × BlindState mFts mWots) :=
  match st.rLoMap msg with
  | some r => pure (r, st)
  | none => do
      let r ← ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let hit := st.pending.any fun g => match g with
        | .rLo m' v => decide (m' = msg ∧ v = r)
        | _ => false
      let pend' := st.pending.filter fun g => match g with
        | .rLo m' _ => decide (m' ≠ msg)
        | _ => true
      pure (r, { st with
        rLoMap := Function.update st.rLoMap msg (some r)
        badNonTag3 := st.badNonTag3 || hit
        pending := pend' })

noncomputable def ensureNh {mFts mWots : Nat} (st : BlindState mFts mWots) (s : Site) :
    ProbComp (BitVec 127 × BlindState mFts mWots) :=
  match st.nhMap s with
  | some h => pure (h, st)
  | none => do
      let h ← ($ᵗ BitVec 127 : ProbComp (BitVec 127))
      pure (h, { st with nhMap := Function.update st.nhMap s (some h) })

noncomputable def ensureWotsTgt {mFts mWots : Nat} (st : BlindState mFts mWots) (w : WotsLeaf) :
    ProbComp (ValidWots w.l.val × BlindState mFts mWots) :=
  match st.wotsTgtMap w with
  | some tgt => pure (tgt, st)
  | none => do
      let tgt ← sampleValidWots w.l.val
      pure (tgt, { st with wotsTgtMap := Function.update st.wotsTgtMap w (some tgt) })

noncomputable def ensureWotsRaw {mFts mWots : Nat} (st : BlindState mFts mWots) (w : WotsLeaf) :
    ProbComp ((Fin mWots → BitVec 256) × BlindState mFts mWots) :=
  match st.wotsRawMap w with
  | some raw => pure (raw, st)
  | none => do
      let (tgt, st1) ← ensureWotsTgt st w
      let raw0 ← sampleVec mWots
      let raw := patchWotsPrefix w mWots raw0 tgt
      pure (raw, { st1 with wotsRawMap := Function.update st1.wotsRawMap w (some raw) })

/-! #### 5c (cont.). Online Blind Query, Sign Step, Interact, and Full Blind Game -/

noncomputable def blindAllowed {mFts mWots : Nat} (st : BlindState mFts mWots) (q : Query) :
    Option (ProbComp (BitVec 256 × BlindState mFts mWots)) := by
  classical
  exact
    match frame q with
    | some (s, xs) =>
        if xs = (parents s).map (labelNode (partialCircuitVals st)) ∧
            ∀ u ∈ parents s, Disclosed st.sd st.sw u then
          some (ensureNh st s >>= fun p =>
            pure (combineSiteAns ((st.nvMap s).getD 0) p.1, p.2))
        else none
    | none =>
      match hMsgFrame q with
      | some (c, r, msg) =>
          match st.ftsMap msg with
          | some raw =>
              if h : msg ∈ st.signedMsgs ∧ st.rLoMap msg = some r ∧
                  inSearchPrefix decodeHMsg mFts raw c then
                some (pure (raw ⟨c, h.2.2.1⟩, st))
              else none
          | none => none
      | none =>
        match wotsFrame q with
        | some (w, c, nd) =>
            match st.wotsRawMap w with
            | some raw =>
                if h : (st.sw w).isSome ∧ st.nvMap (honestMsgSite w) = some nd ∧
                    inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val)
                      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) c then
                  some (pure (raw ⟨c, lt_of_lt_of_le h.2.2.1 (htSearchCap_le mWots w.l.val)⟩, st))
                else none
            | none => none
        | none => none

/-- Online Case-2 bad-event update after drawing a fresh uniform `y` for uncached `q`.
    (For Tag 4, `ensureWotsTgt` has already populated `st.wotsTgtMap w = some tgt`.) -/
noncomputable def blindRecordBad {mFts mWots : Nat} (st : BlindState mFts mWots) (q : Query)
    (y : BitVec 256) : BlindState mFts mWots := by
  classical
  let stC := { st with cache := st.cache.cacheQuery q y }
  exact
    match frame q with
    | some (s, xs) =>
        let pendPar : List PendingGuess :=
          match firstUndisclosedIdx st.sd st.sw 0 (parents s) with
          | none => st.pending
          | some (i, u) =>
              match xs[i]? with
              | none => st.pending
              | some nd_i =>
                  match u with
                  | .inl sd => .seed sd (nodeLo nd_i) :: st.pending
                  | .inr sPar => .site sPar nd_i :: st.pending
        if s = topRootSite then
          let hitTop := decide (nodeLo (ansNode y) = nodeLo ((st.nvMap topRootSite).getD 0))
          { stC with badNonTag3 := st.badNonTag3 || hitTop, pending := pendPar }
        else
          match st.nvMap s with
          | some nd_s =>
              let hitOut := decide (nz (siteNarrow s) (ansNode y) = nz (siteNarrow s) nd_s)
              { stC with badNonTag3 := st.badNonTag3 || hitOut, pending := pendPar }
          | none =>
              { stC with pending := .site s (nz (siteNarrow s) (ansNode y)) :: pendPar }
    | none =>
        if queryTag q = TAG_PRF then
          { stC with pending := .skSeed (extractSkSeed q) :: st.pending }
        else if queryTag q = TAG_PRF_MSG then
          { stC with pending := .skPrf (extractSkPrf q) :: st.pending }
        else
          match hMsgFrame q with
          | some (_, r, msg) =>
              let pend' := if msg ∉ st.signedMsgs then .rLo msg r :: st.pending else st.pending
              { stC with pending := pend', tag3Ans := y :: st.tag3Ans }
          | none =>
              match wotsFrame q with
              | some (w, _, nd) =>
                  let hit4 := match st.wotsTgtMap w with
                    | some tgt => decide (decodeWots w.l.val y = some tgt.1)
                    | none => false
                  let pend' := if st.sw w = none then .site (honestMsgSite w) nd :: st.pending else st.pending
                  { stC with badNonTag3 := st.badNonTag3 || hit4, pending := pend' }
              | none => stC

noncomputable def blindQuery {mFts mWots : Nat} (st : BlindState mFts mWots) (q : Query) :
    ProbComp (BitVec 256 × BlindState mFts mWots) :=
  match blindAllowed st q with
  | some act => act
  | none =>
      match st.cache q with
      | some y => pure (y, st)
      | none =>
          match wotsFrame q with
          | some (w, _, _) => do
              let (_, st1) ← ensureWotsTgt st w
              let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              pure (y, blindRecordBad st1 q y)
          | none => do
              let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              pure (y, blindRecordBad st q y)

noncomputable def blindRunHash {α : Type} {mFts mWots : Nat} :
    OracleComp HashSpec α → BlindState mFts mWots → ProbComp (α × BlindState mFts mWots) :=
  OracleComp.construct
    (fun a st => pure (a, st))
    (fun q _ recur st => blindQuery st q >>= fun p => recur p.1 p.2)

theorem blindRunHash_pure {α : Type} {mFts mWots : Nat} (a : α) (st : BlindState mFts mWots) :
    blindRunHash (pure a) st = pure (a, st) := by
  simp [blindRunHash]

theorem blindRunHash_query {α : Type} {mFts mWots : Nat} (q : Query)
    (k : BitVec 256 → OracleComp HashSpec α) (st : BlindState mFts mWots) :
    blindRunHash ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) st =
      blindQuery st q >>= fun p => blindRunHash (k p.1) p.2 := by
  simp [blindRunHash]

noncomputable def blindEnsureFts {mFts mWots : Nat} (st : BlindState mFts mWots) (msg : Message) :
    ProbComp ((Fin mFts → BitVec 256) × BlindState mFts mWots) :=
  match st.ftsMap msg with
  | some raw => pure (raw, st)
  | none =>
      match st.tapeRest with
      | gd :: rest => do
          let raw0 ← sampleVec mFts
          let raw := patchAt decodeHMsg reencodeHMsg mFts raw0 gd
          pure (raw, { st with ftsMap := Function.update st.ftsMap msg (some raw), tapeRest := rest })
      | [] => do
          let raw ← sampleVec mFts
          pure (raw, { st with ftsMap := Function.update st.ftsMap msg (some raw) })

noncomputable def blindSignFromRaw {mFts mWots : Nat} (st : BlindState mFts mWots) (msg : Message)
    (rawFts : Fin mFts → BitVec 256) :
    ProbComp (Option (Bytes S_BYTES) × BlindState mFts mWots) :=
  match firstSome decodeHMsg mFts rawFts with
  | none => pure (none, { st with log := st.log ++ [⟨msg, none⟩] })
  | some (ctrFts, gd) => do
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      let (r0, st0) ← ensureWotsRaw st (wotsLeafOfPos ⟨0, by decide⟩ pos)
      let (r1, st1) ← ensureWotsRaw st0 (wotsLeafOfPos ⟨1, by decide⟩ pos)
      let (r2, st2) ← ensureWotsRaw st1 (wotsLeafOfPos ⟨2, by decide⟩ pos)
      let (r3, st3) ← ensureWotsRaw st2 (wotsLeafOfPos ⟨3, by decide⟩ pos)
      match firstSome (decodeWots 0) (htSearchCap mWots 0) (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0),
            firstSome (decodeWots 1) (htSearchCap mWots 1) (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1),
            firstSome (decodeWots 2) (htSearchCap mWots 2) (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2),
            firstSome (decodeWots 3) (htSearchCap mWots 3) (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) with
      | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) => do
          let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
          let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
          let (r, st5) ← revealRLo st3 msg
          let st6 ← revealLabels st5 (sigDisclosedLabels gd cws)
          let sig := encodeSig
            { r := r
              nodes := canonicalSigNodes (partialCircuitVals st6) gd cws
              ctrFts := BitVec.ofNat 26 ctrFts
              ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) }
          pure (some sig,
            { st6 with
              sd := gd :: st6.sd
              sw := updateSw4 st6.sw pos ctrs cws
              signedMsgs := msg :: st6.signedMsgs
              log := st6.log ++ [⟨msg, some sig⟩] })
      | _, _, _, _ =>
          pure (none, { st3 with log := st3.log ++ [⟨msg, none⟩] })

noncomputable def blindSignStep {mFts mWots : Nat} (st : BlindState mFts mWots) (msg : Message) :
    ProbComp (Option (Bytes S_BYTES) × BlindState mFts mWots) :=
  blindEnsureFts st msg >>= fun p => blindSignFromRaw p.2 msg p.1

noncomputable def blindInteract {α : Type} {mFts mWots : Nat} :
    OracleComp (World + SigningSpec bgs4Sizes) α → Nat → Nat → BlindState mFts mWots →
    ProbComp (Option (α × Nat) × BlindState mFts mWots) :=
  OracleComp.construct
    (fun a rem _ st => pure (some (a, rem), st))
    (fun q _ recur rem srem st =>
      match q with
      | .inl (.inl coin) =>
          query (spec := unifSpec) coin >>= fun x => recur x rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else blindQuery st hq >>= fun p => recur p.1 (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else blindSignStep st msg >>= fun p => recur p.1 (rem - 1) (srem - 1) p.2)

theorem blindInteract_pure {α : Type} {mFts mWots : Nat} (a : α) (rem srem : Nat)
    (st : BlindState mFts mWots) :
    blindInteract (pure a) rem srem st = pure (some (a, rem), st) := by
  simp [blindInteract]

theorem blindInteract_query {α : Type} {mFts mWots : Nat}
    (q : (World + SigningSpec bgs4Sizes).Domain)
    (k : (World + SigningSpec bgs4Sizes).Range q → OracleComp (World + SigningSpec bgs4Sizes) α)
    (rem srem : Nat) (st : BlindState mFts mWots) :
    blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) q) :
        OracleComp (World + SigningSpec bgs4Sizes) _) >>= k) rem srem st =
      match q with
      | .inl (.inl coin) =>
          query (spec := unifSpec) coin >>= fun x => blindInteract (k x) rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else blindQuery st hq >>= fun p => blindInteract (k p.1) (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else blindSignStep st msg >>= fun p => blindInteract (k p.1) (rem - 1) (srem - 1) p.2 := by
  cases q with
  | inl qW => cases qW <;> simp [blindInteract]
  | inr _ => simp [blindInteract]

/-- Full online blind game parameterized by a fixed pre-sampled digest tape. -/
noncomputable def runBlindGame (mFts mWots Q : Nat) (adv : Adversary bgs4Sizes)
    (tape : List GoodDigest) : ProbComp (BlindState mFts mWots) := do
  let topNd ← ($ᵗ Node : ProbComp Node)
  let pk := nodeLo topNd
  let (res, st1) ← blindInteract (adv pk) Q (min Q LIFETIME) (initBlindState topNd tape)
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then
        pure st1
      else
        let (_, st2) ← blindRunHash
          (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st1
        pure st2
  | _ => pure st1

/-! #### 5c (cont.). The 7 Absorption Laws for `extendSecrets` -/

private theorem extendSecrets_sv_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (sd : Seed) (hnone : st.svMap sd = none) (x : BitVec 128) (ω : FullSecrets mFts mWots) :
    extendSecrets { st with svMap := Function.update st.svMap sd (some x) } ω =
      extendSecrets st { ω with v := { ω.v with sv := Function.update ω.v.sv sd x } } := by
  unfold extendSecrets; congr 1; congr 1
  funext sd'; by_cases h : sd' = sd
  · subst h; simp [hnone]
  · simp [Function.update_of_ne h]

private theorem extendSecrets_nv_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (s : Site) (hnone : st.nvMap s = none) (nd : Node) (ω : FullSecrets mFts mWots) :
    extendSecrets { st with nvMap := Function.update st.nvMap s (some nd) } ω =
      extendSecrets st { ω with v := { ω.v with nv := Function.update ω.v.nv s nd } } := by
  unfold extendSecrets; congr 1; congr 1
  funext s'; by_cases h : s' = s
  · subst h; simp [hnone]
  · simp [Function.update_of_ne h]

private theorem extendSecrets_nh_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (s : Site) (hnone : st.nhMap s = none) (nh : BitVec 127) (ω : FullSecrets mFts mWots) :
    extendSecrets { st with nhMap := Function.update st.nhMap s (some nh) } ω =
      extendSecrets st { ω with v := { ω.v with nh := Function.update ω.v.nh s nh } } := by
  unfold extendSecrets; congr 1; congr 1
  funext s'; by_cases h : s' = s
  · subst h; simp [hnone]
  · simp [Function.update_of_ne h]

private theorem extendSecrets_rLo_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (m : Message) (hnone : st.rLoMap m = none) (r : BitVec 128) (ω : FullSecrets mFts mWots) :
    extendSecrets { st with rLoMap := Function.update st.rLoMap m (some r) } ω =
      extendSecrets st { ω with rLo := Function.update ω.rLo m r } := by
  unfold extendSecrets; congr 1
  funext m'; by_cases h : m' = m
  · subst h; simp [hnone]
  · simp [Function.update_of_ne h]

private theorem extendSecrets_fts_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (m : Message) (hnone : st.ftsMap m = none) (raw : Fin mFts → BitVec 256) (ω : FullSecrets mFts mWots) :
    extendSecrets { st with ftsMap := Function.update st.ftsMap m (some raw) } ω =
      extendSecrets st { ω with ftsRaw := Function.update ω.ftsRaw m raw } := by
  unfold extendSecrets; congr 1
  funext m'; by_cases h : m' = m
  · subst h; simp [hnone]
  · simp [Function.update_of_ne h]

private theorem extendSecrets_wotsRaw_update_of_tgt {mFts mWots : Nat} (st : BlindState mFts mWots)
    (w : WotsLeaf) (hnone : st.wotsRawMap w = none) (tgt : ValidWots w.l.val) (htgt : st.wotsTgtMap w = some tgt)
    (raw0 : Fin mWots → BitVec 256) (ω : FullSecrets mFts mWots) :
    extendSecrets { st with wotsRawMap := Function.update st.wotsRawMap w (some (patchWotsPrefix w mWots raw0 tgt)) } ω =
      extendSecrets st { ω with wotsRaw := Function.update ω.wotsRaw w raw0 } := by
  unfold extendSecrets; congr 1
  funext w'; by_cases h : w' = w
  · subst h; simp [hnone, htgt]
  · simp [Function.update_of_ne h]

private theorem extendSecrets_wotsTgt_update_of_none {mFts mWots : Nat} (st : BlindState mFts mWots)
    (w : WotsLeaf) (hnoneRaw : st.wotsRawMap w = none) (hnoneTgt : st.wotsTgtMap w = none)
    (tgt : ValidWots w.l.val) (ω : FullSecrets mFts mWots) :
    extendSecrets { st with wotsTgtMap := Function.update st.wotsTgtMap w (some tgt) } ω =
      extendSecrets st { ω with wotsRaw := Function.update ω.wotsRaw w (patchWotsPrefix w mWots (ω.wotsRaw w) tgt) } := by
  unfold extendSecrets; congr 1
  funext w'; by_cases h : w' = w
  · subst h; simp [hnoneRaw, hnoneTgt]
  · simp [Function.update_of_ne h]

private theorem absorb_sv {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (sd : Seed) (hnone : st.svMap sd = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun x =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extendSecrets { st with svMap := Function.update st.svMap sd (some x) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extendSecrets st ω)] := by
  simp_rw [extendSecrets_sv_update_of_none st sd hnone]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 128) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  exact sampleFn_update_absorb (listSeed D) (listSeed_nodup D) 0 ($ᵗ BitVec 128) (by simp)
    sd (hD.seed sd) (fun sv => do
      let nv ← sampleFn (listSite D) 0 ($ᵗ Node : ProbComp Node)
      let nh ← sampleFn (listSite D) 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127))
      let rLo ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let rHi ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let ftsRaw ← sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts)
      let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
      k (extendSecrets st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

private theorem absorb_nv {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (s : Site) (hnone : st.nvMap s = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[($ᵗ Node : ProbComp Node) >>= fun nd =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extendSecrets { st with nvMap := Function.update st.nvMap s (some nd) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extendSecrets st ω)] := by
  simp_rw [extendSecrets_nv_update_of_none st s hnone]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap ($ᵗ Node) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap ($ᵗ Node) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  exact sampleFn_update_absorb (listSite D) (listSite_nodup D) 0 ($ᵗ Node) (by simp)
    s (hD.site s) (fun nv => do
      let nh ← sampleFn (listSite D) 0 ($ᵗ BitVec 127 : ProbComp (BitVec 127))
      let rLo ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let rHi ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let ftsRaw ← sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts)
      let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
      k (extendSecrets st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

private theorem absorb_nh {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (s : Site) (hnone : st.nhMap s = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[($ᵗ BitVec 127 : ProbComp (BitVec 127)) >>= fun nh =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extendSecrets { st with nhMap := Function.update st.nhMap s (some nh) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extendSecrets st ω)] := by
  simp_rw [extendSecrets_nh_update_of_none st s hnone]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 127) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 127) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 127) (sampleFn (listSite D) 0 ($ᵗ Node))]
  apply evalSPMF_bind_congr' _; intro nv
  exact sampleFn_update_absorb (listSite D) (listSite_nodup D) 0 ($ᵗ BitVec 127) (by simp)
    s (hD.site s) (fun nh => do
      let rLo ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let rHi ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let ftsRaw ← sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts)
      let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
      k (extendSecrets st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

private theorem absorb_rLo {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (m : Message) (hnone : st.rLoMap m = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun r =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extendSecrets { st with rLoMap := Function.update st.rLoMap m (some r) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extendSecrets st ω)] := by
  simp_rw [extendSecrets_rLo_update_of_none st m hnone]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 128) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 128) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 128) (sampleFn (listSite D) 0 ($ᵗ Node))]
  apply evalSPMF_bind_congr' _; intro nv
  rw [evalSPMF_bind_bind_swap ($ᵗ BitVec 128) (sampleFn (listSite D) 0 ($ᵗ BitVec 127))]
  apply evalSPMF_bind_congr' _; intro nh
  exact sampleFn_update_absorb (listMsg D) (listMsg_nodup D) 0 ($ᵗ BitVec 128) (by simp)
    m (hD.msg m) (fun rLo => do
      let rHi ← sampleFn (listMsg D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
      let ftsRaw ← sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts)
      let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
      k (extendSecrets st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

private theorem absorb_fts_raw {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (m : Message) (hnone : st.ftsMap m = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[sampleVec mFts >>= fun raw =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extendSecrets { st with ftsMap := Function.update st.ftsMap m (some raw) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extendSecrets st ω)] := by
  simp_rw [extendSecrets_fts_update_of_none st m hnone]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) (sampleFn (listSite D) 0 ($ᵗ Node))]
  apply evalSPMF_bind_congr' _; intro nv
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) (sampleFn (listSite D) 0 ($ᵗ BitVec 127))]
  apply evalSPMF_bind_congr' _; intro nh
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rLo
  rw [evalSPMF_bind_bind_swap (sampleVec mFts) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rHi
  exact sampleFn_update_absorb (listMsg D) (listMsg_nodup D) (fun _ => 0) (sampleVec mFts) (by simp)
    m (hD.msg m) (fun ftsRaw => do
      let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
      k (extendSecrets st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

private theorem absorb_fts_patch {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (m : Message) (hnone : st.ftsMap m = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[sampleGoodDigest >>= fun gd => sampleVec mFts >>= fun raw0 =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extendSecrets { st with ftsMap := Function.update st.ftsMap m (some (patchAt decodeHMsg reencodeHMsg mFts raw0 gd)) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extendSecrets st ω)] := by
  rw [evalSPMF_bind_bind_swap sampleGoodDigest (sampleVec mFts)]
  have h1 :
      𝒮[sampleVec mFts >>= fun raw0 => sampleGoodDigest >>= fun gd =>
        sampleFullSecrets mFts mWots D >>= fun ω =>
          k (extendSecrets { st with ftsMap := Function.update st.ftsMap m (some (patchAt decodeHMsg reencodeHMsg mFts raw0 gd)) } ω)] =
      𝒮[(sampleVec mFts >>= fun raw0 => sampleGoodDigest >>= fun gd =>
          pure (patchAt decodeHMsg reencodeHMsg mFts raw0 gd)) >>= fun raw =>
        sampleFullSecrets mFts mWots D >>= fun ω =>
          k (extendSecrets { st with ftsMap := Function.update st.ftsMap m (some raw) } ω)] := by
    simp only [bind_assoc, pure_bind]
  rw [h1, evalSPMF_bind_left (patchFts_law mFts)]
  exact absorb_fts_raw hD st m hnone k

private theorem absorb_wotsRaw_of_tgt {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (w : WotsLeaf) (hnone : st.wotsRawMap w = none)
    (tgt : ValidWots w.l.val) (htgt : st.wotsTgtMap w = some tgt)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[sampleVec mWots >>= fun raw0 =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extendSecrets { st with wotsRawMap := Function.update st.wotsRawMap w (some (patchWotsPrefix w mWots raw0 tgt)) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extendSecrets st ω)] := by
  simp_rw [extendSecrets_wotsRaw_update_of_tgt st w hnone tgt htgt]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listSite D) 0 ($ᵗ Node))]
  apply evalSPMF_bind_congr' _; intro nv
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listSite D) 0 ($ᵗ BitVec 127))]
  apply evalSPMF_bind_congr' _; intro nh
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rLo
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rHi
  rw [evalSPMF_bind_bind_swap (sampleVec mWots) (sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts))]
  apply evalSPMF_bind_congr' _; intro ftsRaw
  exact sampleFn_update_absorb (listWots D) (listWots_nodup D) (fun _ => 0) (sampleVec mWots) (by simp)
    w (hD.wots w) (fun wotsRaw =>
      k (extendSecrets st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw }))

private theorem absorb_wotsTgt {β : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (w : WotsLeaf)
    (hnoneRaw : st.wotsRawMap w = none) (hnoneTgt : st.wotsTgtMap w = none)
    (k : FullSecrets mFts mWots → ProbComp β) :
    𝒮[sampleValidWots w.l.val >>= fun tgt =>
      sampleFullSecrets mFts mWots D >>= fun ω =>
        k (extendSecrets { st with wotsTgtMap := Function.update st.wotsTgtMap w (some tgt) } ω)] =
    𝒮[sampleFullSecrets mFts mWots D >>= fun ω => k (extendSecrets st ω)] := by
  simp_rw [extendSecrets_wotsTgt_update_of_none st w hnoneRaw hnoneTgt]
  unfold sampleFullSecrets sampleFullSecretsForSk
  simp only [bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap (sampleValidWots w.l.val) ($ᵗ SecretKey)]
  apply evalSPMF_bind_congr' _; intro sk
  rw [evalSPMF_bind_bind_swap (sampleValidWots w.l.val) (sampleFn (listSeed D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro sv
  rw [evalSPMF_bind_bind_swap (sampleValidWots w.l.val) (sampleFn (listSite D) 0 ($ᵗ Node))]
  apply evalSPMF_bind_congr' _; intro nv
  rw [evalSPMF_bind_bind_swap (sampleValidWots w.l.val) (sampleFn (listSite D) 0 ($ᵗ BitVec 127))]
  apply evalSPMF_bind_congr' _; intro nh
  rw [evalSPMF_bind_bind_swap (sampleValidWots w.l.val) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rLo
  rw [evalSPMF_bind_bind_swap (sampleValidWots w.l.val) (sampleFn (listMsg D) 0 ($ᵗ BitVec 128))]
  apply evalSPMF_bind_congr' _; intro rHi
  rw [evalSPMF_bind_bind_swap (sampleValidWots w.l.val) (sampleFn (listMsg D) (fun _ => 0) (sampleVec mFts))]
  apply evalSPMF_bind_congr' _; intro ftsRaw
  let g : (WotsLeaf → Fin mWots → BitVec 256) → ProbComp β := fun wotsRaw =>
    k (extendSecrets st { sk, v := ⟨sv, nv, nh⟩, rLo, rHi, ftsRaw, wotsRaw })
  have her := sampleFn_erase (listWots D) (listWots_nodup D) (fun _ => 0) (sampleVec mWots) w (hD.wots w)
  have hL :
      𝒮[sampleValidWots w.l.val >>= fun tgt =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec mWots) >>= fun wotsRaw =>
          g (Function.update wotsRaw w (patchWotsPrefix w mWots (wotsRaw w) tgt))] =
      𝒮[sampleValidWots w.l.val >>= fun tgt =>
        sampleVec mWots >>= fun raw0 =>
        sampleFn ((listWots D).erase w) (fun _ => 0) (sampleVec mWots) >>= fun f =>
          g (Function.update f w (patchWotsPrefix w mWots raw0 tgt))] := by
    apply evalSPMF_bind_congr' _; intro tgt
    rw [evalSPMF_bind_left her]
    simp only [bind_assoc, pure_bind]
    apply evalSPMF_bind_congr' _; intro raw0
    apply evalSPMF_bind_congr' _; intro f
    simp only [Function.update_self, Function.update_idem]
  have hR :
      𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec mWots) >>= g] =
      𝒮[sampleVec mWots >>= fun raw =>
        sampleFn ((listWots D).erase w) (fun _ => 0) (sampleVec mWots) >>= fun f =>
          g (Function.update f w raw)] := by
    rw [evalSPMF_bind_left her]
    simp only [bind_assoc, pure_bind]
  change 𝒮[sampleValidWots w.l.val >>= fun tgt =>
      sampleFn (listWots D) (fun _ => 0) (sampleVec mWots) >>= fun wotsRaw =>
        g (Function.update wotsRaw w (patchWotsPrefix w mWots (wotsRaw w) tgt))] =
    𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec mWots) >>= g]
  rw [hL, hR, evalSPMF_bind_bind_swap (sampleValidWots w.l.val) (sampleVec mWots)]
  have hP :
      𝒮[sampleVec mWots >>= fun raw0 => sampleValidWots w.l.val >>= fun tgt =>
        sampleFn ((listWots D).erase w) (fun _ => 0) (sampleVec mWots) >>= fun f =>
          g (Function.update f w (patchWotsPrefix w mWots raw0 tgt))] =
      𝒮[(sampleVec mWots >>= fun raw0 => sampleValidWots w.l.val >>= fun tgt =>
          pure (patchWotsPrefix w mWots raw0 tgt)) >>= fun raw =>
        sampleFn ((listWots D).erase w) (fun _ => 0) (sampleVec mWots) >>= fun f =>
          g (Function.update f w raw)] := by
    simp only [bind_assoc, pure_bind]
  rw [hP, evalSPMF_bind_left (patchWotsPrefix_law w mWots)]

/-! #### 5c (cont.). `tapeRest`-Invariance, `BlindInv`, and `DetDom` -/

private theorem map_ensureNh_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (s : Site) (t : List GoodDigest) :
    ensureNh { st with tapeRest := t } s =
      (fun p => (p.1, { p.2 with tapeRest := t })) <$> ensureNh st s := by
  unfold ensureNh
  cases st.nhMap s with
  | some _ => simp only [map_pure]
  | none => simp only [map_eq_pure_bind, bind_assoc, pure_bind]

private theorem map_ensureWotsTgt_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (w : WotsLeaf) (t : List GoodDigest) :
    ensureWotsTgt { st with tapeRest := t } w =
      (fun p => (p.1, { p.2 with tapeRest := t })) <$> ensureWotsTgt st w := by
  unfold ensureWotsTgt
  cases st.wotsTgtMap w with
  | some _ => simp only [map_pure]
  | none => simp only [map_eq_pure_bind, bind_assoc, pure_bind]

private theorem map_ensureWotsRaw_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (w : WotsLeaf) (t : List GoodDigest) :
    ensureWotsRaw { st with tapeRest := t } w =
      (fun p => (p.1, { p.2 with tapeRest := t })) <$> ensureWotsRaw st w := by
  unfold ensureWotsRaw
  cases st.wotsRawMap w with
  | some _ => simp only [map_pure]
  | none =>
    dsimp only
    rw [map_ensureWotsTgt_tapeRest]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]

private theorem map_revealSeed_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (sd : Seed) (t : List GoodDigest) :
    revealSeed { st with tapeRest := t } sd =
      (fun st' => { st' with tapeRest := t }) <$> revealSeed st sd := by
  unfold revealSeed
  cases st.svMap sd with
  | some _ => simp only [map_pure]
  | none => simp only [map_eq_pure_bind, bind_assoc, pure_bind]

private theorem map_revealSite_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (s : Site) (t : List GoodDigest) :
    revealSite { st with tapeRest := t } s =
      (fun st' => { st' with tapeRest := t }) <$> revealSite st s := by
  unfold revealSite
  cases st.nvMap s with
  | some _ => simp only [map_pure]
  | none => simp only [map_eq_pure_bind, bind_assoc, pure_bind]

private theorem map_revealLabels_tapeRest {mFts mWots : Nat} (L : List Label)
    (st : BlindState mFts mWots) (t : List GoodDigest) :
    revealLabels { st with tapeRest := t } L =
      (fun st' => { st' with tapeRest := t }) <$> revealLabels st L := by
  induction L generalizing st with
  | nil => simp only [revealLabels, map_pure]
  | cons u rest ih =>
    simp only [revealLabels]
    cases u with
    | inl sd =>
      simp only [revealLabel, map_revealSeed_tapeRest, map_eq_pure_bind, bind_assoc, pure_bind]
      apply congrArg (Bind.bind _); funext st'; rw [ih st', map_eq_pure_bind]
    | inr s =>
      simp only [revealLabel, map_revealSite_tapeRest, map_eq_pure_bind, bind_assoc, pure_bind]
      apply congrArg (Bind.bind _); funext st'; rw [ih st', map_eq_pure_bind]

private theorem map_revealRLo_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (msg : Message) (t : List GoodDigest) :
    revealRLo { st with tapeRest := t } msg =
      (fun p => (p.1, { p.2 with tapeRest := t })) <$> revealRLo st msg := by
  unfold revealRLo
  cases st.rLoMap msg with
  | some _ => simp only [map_pure]
  | none => simp only [map_eq_pure_bind, bind_assoc, pure_bind]

private theorem blindAllowed_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (q : Query) (t : List GoodDigest) :
    blindAllowed { st with tapeRest := t } q =
      (Option.map (fun act => (fun p => (p.1, { p.2 with tapeRest := t })) <$> act)) (blindAllowed st q) := by
  classical
  unfold blindAllowed
  cases frame q with
  | some p =>
    rcases p with ⟨s, xs⟩; dsimp only
    have hpcv : partialCircuitVals { st with tapeRest := t } = partialCircuitVals st := rfl
    rw [hpcv]
    split_ifs
    · dsimp only [Option.map_some]; congr 1
      rw [map_ensureNh_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    · rfl
  | none =>
    cases hMsgFrame q with
    | some p =>
      rcases p with ⟨c, r, msg⟩; dsimp only
      cases st.ftsMap msg with
      | none => rfl
      | some raw => dsimp only; split_ifs <;> simp only [Option.map_some, Option.map_none, map_pure]
    | none =>
      cases wotsFrame q with
      | some p =>
        rcases p with ⟨w, c, nd⟩; dsimp only
        cases st.wotsRawMap w with
        | none => rfl
        | some raw => dsimp only; split_ifs <;> simp only [Option.map_some, Option.map_none, map_pure]
      | none => rfl

private theorem blindRecordBad_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (q : Query) (y : BitVec 256) (t : List GoodDigest) :
    blindRecordBad { st with tapeRest := t } q y = { blindRecordBad st q y with tapeRest := t } := by
  classical
  unfold blindRecordBad; dsimp only
  cases frame q with
  | some p =>
    rcases p with ⟨s, xs⟩; dsimp only
    split_ifs
    · rfl
    · cases st.nvMap s <;> rfl
  | none =>
    split_ifs
    · rfl
    · rfl
    · cases hMsgFrame q with
      | some _ => rfl
      | none =>
        cases wotsFrame q with
        | some _ => rfl
        | none => rfl

private theorem map_blindQuery_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (q : Query) (t : List GoodDigest) :
    blindQuery { st with tapeRest := t } q =
      (fun p => (p.1, { p.2 with tapeRest := t })) <$> blindQuery st q := by
  unfold blindQuery
  rw [blindAllowed_tapeRest]
  cases blindAllowed st q with
  | some act => rfl
  | none =>
    simp only [Option.map_none]
    cases st.cache q with
    | some y => simp only [map_pure]
    | none =>
      cases wotsFrame q with
      | some p =>
        rcases p with ⟨w, _, _⟩; dsimp only
        rw [map_ensureWotsTgt_tapeRest]
        simp only [map_eq_pure_bind, bind_assoc, pure_bind, blindRecordBad_tapeRest]
      | none =>
        simp only [map_eq_pure_bind, bind_assoc, pure_bind, blindRecordBad_tapeRest]

private theorem map_blindRunHash_tapeRest {α : Type} {mFts mWots : Nat}
    (p : OracleComp HashSpec α) (st : BlindState mFts mWots) (t : List GoodDigest) :
    blindRunHash p { st with tapeRest := t } =
      (fun r => (r.1, { r.2 with tapeRest := t })) <$> blindRunHash p st := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp only [blindRunHash_pure, map_pure]
  | query_bind q k ih =>
    rw [blindRunHash_query, blindRunHash_query, map_blindQuery_tapeRest]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r; rw [ih r.1 r.2, map_eq_pure_bind]

private theorem map_blindSignFromRaw_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (msg : Message) (rawFts : Fin mFts → BitVec 256) (t : List GoodDigest) :
    blindSignFromRaw { st with tapeRest := t } msg rawFts =
      (fun r => (r.1, { r.2 with tapeRest := t })) <$> blindSignFromRaw st msg rawFts := by
  unfold blindSignFromRaw
  generalize firstSome decodeHMsg mFts rawFts = oFts
  cases oFts with
  | none => simp only [map_pure]
  | some p =>
    rcases p with ⟨ctrFts, gd⟩; dsimp only
    simp only [map_eq_pure_bind, bind_assoc]
    rw [map_ensureWotsRaw_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r0
    rw [map_ensureWotsRaw_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r1
    rw [map_ensureWotsRaw_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r2
    rw [map_ensureWotsRaw_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r3
    generalize firstSome (decodeWots 0) (htSearchCap mWots 0) (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0.1) = o0
    generalize firstSome (decodeWots 1) (htSearchCap mWots 1) (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1.1) = o1
    generalize firstSome (decodeWots 2) (htSearchCap mWots 2) (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2.1) = o2
    generalize firstSome (decodeWots 3) (htSearchCap mWots 3) (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3.1) = o3
    rcases o0 with _ | ⟨c0, cw0⟩; · simp only [pure_bind]
    rcases o1 with _ | ⟨c1, cw1⟩; · simp only [pure_bind]
    rcases o2 with _ | ⟨c2, cw2⟩; · simp only [pure_bind]
    rcases o3 with _ | ⟨c3, cw3⟩; · simp only [pure_bind]
    dsimp only
    rw [map_revealRLo_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r5
    rw [map_revealLabels_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext st6; rfl

/-- A pending guess targets a secret that has not yet been sampled into `BlindState`. -/
def PendingUnsampled {mFts mWots : Nat} (st : BlindState mFts mWots) : PendingGuess → Prop
  | .skSeed _ => True
  | .skPrf _ => True
  | .seed sd _ => st.svMap sd = none
  | .site s _ => st.nvMap s = none
  | .rLo m _ => st.rLoMap m = none

/-- Internal invariants maintained by `BlindState` throughout `runBlindGame`. -/
structure BlindInv {mFts mWots : Nat} (st : BlindState mFts mWots) : Prop where
  hcons : SignedConsistent st.sd st.sw
  hsv : ∀ sd, (st.svMap sd).isSome ↔ Disclosed st.sd st.sw (.inl sd)
  hnv : ∀ s, (st.nvMap s).isSome ↔ Disclosed st.sd st.sw (.inr s)
  hrLo : ∀ m, (st.rLoMap m).isSome ↔ m ∈ st.signedMsgs
  hftsSigned : ∀ m ∈ st.signedMsgs, (st.ftsMap m).isSome
  hwotsSigned : ∀ w ctr0 cw0, st.sw w = some (ctr0, cw0) →
    ∃ raw, ∃ tgt : ValidWots w.l.val, st.wotsRawMap w = some raw ∧ st.wotsTgtMap w = some tgt ∧
      firstSome (decodeWots w.l.val) (htSearchCap mWots w.l.val)
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) = some (ctr0, cw0) ∧ cw0 = tgt.1
  hwotsRawPatch : ∀ w raw, st.wotsRawMap w = some raw →
    ∃ tgt : ValidWots w.l.val, st.wotsTgtMap w = some tgt ∧
      ∀ c cw, firstSome (decodeWots w.l.val) (htSearchCap mWots w.l.val)
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) = some (c, cw) → cw = tgt.1
  hpending : ∀ g ∈ st.pending, PendingUnsampled st g

/-- Coupling invariant: `BlindState` faithfully tracks `DetState` and dominates `finalBad`. -/
structure DetDom {mFts mWots : Nat} (st : BlindState mFts mWots) (detSt : DetState)
    (ω : FullSecrets mFts mWots) : Prop where
  hsd : detSt.sd = st.sd
  hsw : detSt.sw = st.sw
  hsm : detSt.signedMsgs = st.signedMsgs
  hlog : detSt.log = st.log
  hseen : ∀ q, q ∈ detSt.seenCase2 ↔ (st.cache q).isSome
  hbad : detSt.badNow = true → (st.badNonTag3 || st.pending.any (pendingHit ω)) = true
  htag3 : ∀ y ∈ detSt.tag3Ans, y ∈ st.tag3Ans
  htag4 : ∀ p ∈ detSt.tag4Ans,
    st.badNonTag3 = true ∨ ∃ tgt : ValidWots p.1.l.val, st.wotsTgtMap p.1 = some tgt ∧ decodeWots p.1.l.val p.2 ≠ some tgt.1

private theorem blindInv_tapeRest {mFts mWots : Nat} {st : BlindState mFts mWots}
    (h : BlindInv st) (t : List GoodDigest) : BlindInv { st with tapeRest := t } :=
  ⟨h.hcons, h.hsv, h.hnv, h.hrLo, h.hftsSigned, h.hwotsSigned, h.hwotsRawPatch, h.hpending⟩

private theorem detDom_tapeRest {mFts mWots : Nat} {st : BlindState mFts mWots}
    {detSt : DetState} {ω : FullSecrets mFts mWots}
    (h : DetDom st detSt ω) (t : List GoodDigest) : DetDom { st with tapeRest := t } detSt ω :=
  ⟨h.hsd, h.hsw, h.hsm, h.hlog, h.hseen, h.hbad, h.htag3, h.htag4⟩

theorem blindInv_init {mFts mWots : Nat} (topNd : Node) (tape : List GoodDigest) :
    BlindInv (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) := by
  refine ⟨signedConsistent_empty, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sd; simp [initBlindState, disclosed_empty_iff]
  · intro s
    dsimp only [initBlindState]
    rw [disclosed_empty_iff]
    simp only [Sum.inr.injEq]
    by_cases h : s = topRootSite <;> simp [h]
  · intro m; simp [initBlindState]
  · intro m hm; cases hm
  · intro w ctr0 cw0 h; cases h
  · intro w raw h; cases h
  · intro g hg; cases hg

private theorem detDom_init {mFts mWots : Nat} (topNd : Node) (tape : List GoodDigest)
    (ω : FullSecrets mFts mWots) :
    DetDom (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) initDetState ω := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro q
    change q ∈ ([] : List Query) ↔ ((∅ : QueryCache HashSpec) q).isSome = true
    have hnone : (∅ : QueryCache HashSpec) q = none := rfl
    simp [hnone]
  · intro h; cases h
  · intro y hy; cases hy
  · intro p hp; cases hp

private theorem finalBad_le_blindBad {mFts mWots : Nat} {st : BlindState mFts mWots}
    {detSt : DetState} {ω : FullSecrets mFts mWots}
    (hi : BlindInv st) (hd : DetDom st detSt ω)
    (hfb : finalBad detSt = true) : blindBad st ω = true := by
  unfold finalBad at hfb
  unfold blindBad
  rcases Bool.or_eq_true_iff.mp hfb with h12 | h4
  · rcases Bool.or_eq_true_iff.mp h12 with hbad | h3
    · have hb := hd.hbad hbad
      rcases Bool.or_eq_true_iff.mp hb with hnt3 | hpend
      · simp [hnt3]
      · simp [hpend]
    · obtain ⟨y, hyMem, hyCov⟩ := List.any_eq_true.mp h3
      have hyMem' := hd.htag3 y hyMem
      rw [hd.hsd] at hyCov
      have hany : st.tag3Ans.any (fun y => decide (hMsgCovered st.sd y)) = true :=
        List.any_eq_true.mpr ⟨y, hyMem', hyCov⟩
      simp [hany]
  · obtain ⟨p, hpMem, hpHit⟩ := List.any_eq_true.mp h4
    cases hsw : detSt.sw p.1 with
    | none => rw [hsw] at hpHit; cases hpHit
    | some pair =>
      rcases pair with ⟨ctr0, cw0⟩
      rw [hsw] at hpHit
      have hdec : decodeWots p.1.l.val p.2 = some cw0 := of_decide_eq_true hpHit
      rw [hd.hsw] at hsw
      obtain ⟨_, tgt0, _, htgt0, _, hcw0⟩ := hi.hwotsSigned p.1 ctr0 cw0 hsw
      rcases hd.htag4 p hpMem with hnt3 | ⟨tgt, htgt, hne⟩
      · simp [hnt3]
      · rw [htgt0] at htgt; injection htgt with htEq; subst htEq
        rw [hcw0] at hdec; exact absurd hdec hne

theorem revealSeed_pending_equiv {mFts mWots : Nat} (st : BlindState mFts mWots)
    (sd : Seed) (x : BitVec 128) (ω : FullSecrets mFts mWots) (hx : ω.v.sv sd = x) :
    let hit := st.pending.any fun g => match g with | .seed sd' v => decide (sd' = sd ∧ v = x) | _ => false
    let pend' := st.pending.filter fun g => match g with | .seed sd' _ => decide (sd' ≠ sd) | _ => true
    ((st.badNonTag3 || hit) || pend'.any (pendingHit ω)) =
      (st.badNonTag3 || st.pending.any (pendingHit ω)) := by
  dsimp only
  rw [Bool.or_assoc]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter]
  constructor
  · rintro (⟨g, hg, hhit⟩ | ⟨g, ⟨hg, _⟩, hhit⟩)
    · cases g with
      | seed sd' v =>
        obtain ⟨rfl, rfl⟩ := of_decide_eq_true hhit
        exact ⟨.seed sd' v, hg, by simp [pendingHit, hx]⟩
      | _ => cases hhit
    · exact ⟨g, hg, hhit⟩
  · rintro ⟨g, hg, hhit⟩
    cases g with
    | seed sd' v =>
      by_cases he : sd' = sd
      · subst he
        have hv : v = x := (of_decide_eq_true hhit).trans hx
        exact Or.inl ⟨.seed sd' v, hg, by simp [hv]⟩
      · exact Or.inr ⟨.seed sd' v, ⟨hg, by simp [he]⟩, hhit⟩
    | skSeed v => exact Or.inr ⟨.skSeed v, ⟨hg, rfl⟩, hhit⟩
    | skPrf v => exact Or.inr ⟨.skPrf v, ⟨hg, rfl⟩, hhit⟩
    | site s v => exact Or.inr ⟨.site s v, ⟨hg, rfl⟩, hhit⟩
    | rLo m v => exact Or.inr ⟨.rLo m v, ⟨hg, rfl⟩, hhit⟩

theorem revealSite_pending_equiv {mFts mWots : Nat} (st : BlindState mFts mWots)
    (s : Site) (nd : Node) (ω : FullSecrets mFts mWots) (hnd : ω.v.nv s = nd) :
    let hit := st.pending.any fun g => match g with | .site s' v => decide (s' = s ∧ v = nz (siteNarrow s) nd) | _ => false
    let pend' := st.pending.filter fun g => match g with | .site s' _ => decide (s' ≠ s) | _ => true
    ((st.badNonTag3 || hit) || pend'.any (pendingHit ω)) =
      (st.badNonTag3 || st.pending.any (pendingHit ω)) := by
  dsimp only
  rw [Bool.or_assoc]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter]
  constructor
  · rintro (⟨g, hg, hhit⟩ | ⟨g, ⟨hg, _⟩, hhit⟩)
    · cases g with
      | site s' v =>
        obtain ⟨rfl, hv⟩ := of_decide_eq_true hhit
        exact ⟨.site s' v, hg, by simp [pendingHit, siteVal, hnd, hv]⟩
      | _ => cases hhit
    · exact ⟨g, hg, hhit⟩
  · rintro ⟨g, hg, hhit⟩
    cases g with
    | site s' v =>
      by_cases he : s' = s
      · subst he
        have hv : v = nz (siteNarrow s') nd := (of_decide_eq_true hhit).trans (by rw [siteVal, hnd])
        exact Or.inl ⟨.site s' v, hg, by simp [hv]⟩
      · exact Or.inr ⟨.site s' v, ⟨hg, by simp [he]⟩, hhit⟩
    | skSeed v => exact Or.inr ⟨.skSeed v, ⟨hg, rfl⟩, hhit⟩
    | skPrf v => exact Or.inr ⟨.skPrf v, ⟨hg, rfl⟩, hhit⟩
    | seed sd v => exact Or.inr ⟨.seed sd v, ⟨hg, rfl⟩, hhit⟩
    | rLo m v => exact Or.inr ⟨.rLo m v, ⟨hg, rfl⟩, hhit⟩

theorem revealRLo_pending_equiv {mFts mWots : Nat} (st : BlindState mFts mWots)
    (msg : Message) (r : BitVec 128) (ω : FullSecrets mFts mWots) (hr : ω.rLo msg = r) :
    let hit := st.pending.any fun g => match g with | .rLo m' v => decide (m' = msg ∧ v = r) | _ => false
    let pend' := st.pending.filter fun g => match g with | .rLo m' _ => decide (m' ≠ msg) | _ => true
    ((st.badNonTag3 || hit) || pend'.any (pendingHit ω)) =
      (st.badNonTag3 || st.pending.any (pendingHit ω)) := by
  dsimp only
  rw [Bool.or_assoc]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter]
  constructor
  · rintro (⟨g, hg, hhit⟩ | ⟨g, ⟨hg, _⟩, hhit⟩)
    · cases g with
      | rLo m' v =>
        obtain ⟨rfl, rfl⟩ := of_decide_eq_true hhit
        exact ⟨.rLo m' v, hg, by simp [pendingHit, hr]⟩
      | _ => cases hhit
    · exact ⟨g, hg, hhit⟩
  · rintro ⟨g, hg, hhit⟩
    cases g with
    | rLo m' v =>
      by_cases he : m' = msg
      · subst he
        have hv : v = r := (of_decide_eq_true hhit).trans hr
        exact Or.inl ⟨.rLo m' v, hg, by simp [hv]⟩
      · exact Or.inr ⟨.rLo m' v, ⟨hg, by simp [he]⟩, hhit⟩
    | skSeed v => exact Or.inr ⟨.skSeed v, ⟨hg, rfl⟩, hhit⟩
    | skPrf v => exact Or.inr ⟨.skPrf v, ⟨hg, rfl⟩, hhit⟩
    | seed sd v => exact Or.inr ⟨.seed sd v, ⟨hg, rfl⟩, hhit⟩
    | site s v => exact Or.inr ⟨.site s v, ⟨hg, rfl⟩, hhit⟩

/-! #### 5c (cont.). Query & Sign Coupling Step Lemmas -/

private theorem partialCircuitVals_eq_extend {mFts mWots : Nat} {st : BlindState mFts mWots}
    (hi : BlindInv st) (ωRest : FullSecrets mFts mWots) (u : Label)
    (hdis : Disclosed st.sd st.sw u) :
    labelNode (partialCircuitVals st) u = labelNode (extendSecrets st ωRest).v u := by
  cases u with
  | inl sd =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hi.hsv sd).mpr hdis)
    simp [labelNode, partialCircuitVals, extendSecrets, hx]
  | inr s =>
    obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp ((hi.hnv s).mpr hdis)
    simp [labelNode, siteVal, partialCircuitVals, extendSecrets, hnd]

private theorem blindAllowed_none_iff {mFts mWots : Nat} {st : BlindState mFts mWots}
    {detSt : DetState} {ωRest : FullSecrets mFts mWots}
    (hi : BlindInv st) (hd : DetDom st detSt (extendSecrets st ωRest)) (q : Query) :
    blindAllowed st q = none ↔ allowedAns (extendSecrets st ωRest) detSt q = none := by
  classical
  set ω := extendSecrets st ωRest
  unfold blindAllowed allowedAns
  cases h0 : frame q with
  | some p0 =>
    rcases p0 with ⟨s, xs⟩; dsimp only
    rw [hd.hsd, hd.hsw]
    by_cases hall : ∀ u ∈ parents s, Disclosed st.sd st.sw u
    · have hmap : (parents s).map (labelNode (partialCircuitVals st)) = (parents s).map (labelNode ω.v) := by
        apply List.map_congr_left; intro u hu
        exact partialCircuitVals_eq_extend hi ωRest u (hall u hu)
      rw [hmap]
      by_cases hxs : xs = (parents s).map (labelNode ω.v)
      · rw [if_pos ⟨hxs, hall⟩, if_pos ⟨hxs, hall⟩]; simp
      · rw [if_neg (fun h => hxs h.1), if_neg (fun h => hxs h.1)]
        simp
    · rw [if_neg (fun h => hall h.2), if_neg (fun h => hall h.2)]
      simp
  | none =>
    cases h3 : hMsgFrame q with
    | some p3 =>
      rcases p3 with ⟨c, r, msg⟩; dsimp only
      by_cases hm : msg ∈ st.signedMsgs
      · obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp (hi.hftsSigned msg hm)
        obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp ((hi.hrLo msg).mpr hm)
        rw [hraw]; dsimp only
        have hftsEq : ω.ftsRaw msg = raw := by simp [ω, extendSecrets, hraw]
        have hrEq : ω.rLo msg = r0 := by simp [ω, extendSecrets, hr0]
        by_cases hcond : r = r0 ∧ inSearchPrefix decodeHMsg mFts raw c
        · have h1 : msg ∈ st.signedMsgs ∧ st.rLoMap msg = some r ∧ inSearchPrefix decodeHMsg mFts raw c :=
            ⟨hm, hr0.trans (congrArg some hcond.1.symm), hcond.2⟩
          have h2 : msg ∈ detSt.signedMsgs ∧ r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c :=
            ⟨hd.hsm.symm ▸ hm, hrEq.symm ▸ hcond.1, hftsEq.symm ▸ hcond.2⟩
          rw [dif_pos h1, dif_pos h2]; simp
        · have h1 : ¬ (msg ∈ st.signedMsgs ∧ st.rLoMap msg = some r ∧ inSearchPrefix decodeHMsg mFts raw c) := by
            rintro ⟨_, heq, hp⟩; rw [hr0] at heq; exact hcond ⟨(Option.some.inj heq).symm, hp⟩
          have h2 : ¬ (msg ∈ detSt.signedMsgs ∧ r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c) := by
            rintro ⟨_, heq, hp⟩; rw [hrEq] at heq; rw [hftsEq] at hp; exact hcond ⟨heq, hp⟩
          rw [dif_neg h1, dif_neg h2]
          simp
      · have h2 : ¬ (msg ∈ detSt.signedMsgs ∧ r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c) :=
          fun h => hm (hd.hsm ▸ h.1)
        rw [dif_neg h2]
        cases hraw : st.ftsMap msg with
        | none => dsimp only; simp
        | some raw => dsimp only; rw [dif_neg (fun h => hm h.1)]; simp
    | none =>
      cases h4 : wotsFrame q with
      | some p4 =>
        rcases p4 with ⟨w, c, nd⟩; dsimp only
        by_cases hsw : (st.sw w).isSome = true
        · obtain ⟨⟨ctr0, cw0⟩, hswEq⟩ := Option.isSome_iff_exists.mp hsw
          obtain ⟨raw, _, hraw, _, _, _⟩ := hi.hwotsSigned w ctr0 cw0 hswEq
          have hdis := disclosed_honestMsgSite_of_sw hi.hcons hsw
          obtain ⟨nd0, hnd0⟩ := Option.isSome_iff_exists.mp ((hi.hnv (honestMsgSite w)).mpr hdis)
          rw [hraw]; dsimp only
          have hrawEq : ω.wotsRaw w = raw := by simp [ω, extendSecrets, hraw]
          have hndEq : ω.v.nv (honestMsgSite w) = nd0 := by simp [ω, extendSecrets, hnd0]
          by_cases hcond : nd = nd0 ∧ inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) c
          · have h1 : (st.sw w).isSome = true ∧ st.nvMap (honestMsgSite w) = some nd ∧ inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) c :=
              ⟨hsw, hnd0.trans (congrArg some hcond.1.symm), hcond.2⟩
            have h2 : (detSt.sw w).isSome = true ∧ nd = ω.v.nv (honestMsgSite w) ∧ inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c :=
              ⟨hd.hsw.symm ▸ hsw, hndEq.symm ▸ hcond.1, hrawEq.symm ▸ hcond.2⟩
            rw [dif_pos h1, dif_pos h2]; simp
          · have h1 : ¬ ((st.sw w).isSome = true ∧ st.nvMap (honestMsgSite w) = some nd ∧ inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) c) := by
              rintro ⟨_, heq, hp⟩; rw [hnd0] at heq; exact hcond ⟨(Option.some.inj heq).symm, hp⟩
            have h2 : ¬ ((detSt.sw w).isSome = true ∧ nd = ω.v.nv (honestMsgSite w) ∧ inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c) := by
              rintro ⟨_, heq, hp⟩; rw [hndEq] at heq; rw [hrawEq] at hp; exact hcond ⟨heq, hp⟩
            rw [dif_neg h1, dif_neg h2]
            simp
        · have h2 : ¬ ((detSt.sw w).isSome = true ∧ nd = ω.v.nv (honestMsgSite w) ∧ inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c) :=
            fun h => hsw (hd.hsw ▸ h.1)
          rw [dif_neg h2]
          cases hraw : st.wotsRawMap w with
          | none => dsimp only; simp
          | some raw => dsimp only; rw [dif_neg (fun h => hsw h.1)]; simp
      | none => simp

private theorem blindRecordBad_spec {mFts mWots : Nat} {st : BlindState mFts mWots}
    {detSt : DetState} {ωRest : FullSecrets mFts mWots} {q : Query} {y : BitVec 256}
    (hi : BlindInv st) (hd : DetDom st detSt (extendSecrets st ωRest))
    (hcacheNone : st.cache q = none)
    (hwotsTgt : ∀ w c nd, wotsFrame q = some (w, c, nd) → (st.wotsTgtMap w).isSome) :
    let st' := blindRecordBad st q y
    let ω := extendSecrets st ωRest
    extendSecrets st' ωRest = ω ∧
    BlindInv st' ∧
    DetDom st' (recordBadDet ω detSt q y) ω := by
  classical
  dsimp only
  set ω := extendSecrets st ωRest
  have hnotSeen : q ∉ detSt.seenCase2 := by
    intro hm; have := (hd.hseen q).mp hm; rw [hcacheNone] at this; cases this
  have hcacheSeen : ∀ q', q' ∈ q :: detSt.seenCase2 ↔ ((st.cache.cacheQuery q y) q').isSome = true := by
    intro q'
    by_cases he : q' = q
    · subst he; simp [QueryCache.cacheQuery]
    · simp only [List.mem_cons, he, false_or, hd.hseen q']
      simp [QueryCache.cacheQuery, Function.update_of_ne he]
  have hExt : extendSecrets (blindRecordBad st q y) ωRest = ω := by
    unfold blindRecordBad; dsimp only
    cases frame q with
    | some p =>
      rcases p with ⟨s, xs⟩; dsimp only
      split_ifs
      · rfl
      · cases st.nvMap s <;> rfl
    | none =>
      split_ifs
      · rfl
      · rfl
      · cases hMsgFrame q with
        | some _ => rfl
        | none => cases wotsFrame q with | some _ => rfl | none => rfl
  refine ⟨hExt, ?_, ?_⟩
  · -- BlindInv (blindRecordBad st q y)
    have hmk : ∀ (bn : Bool) (pend : List PendingGuess) (t3 : List (BitVec 256)),
        (∀ g ∈ pend, PendingUnsampled st g) →
        BlindInv { st with cache := st.cache.cacheQuery q y, badNonTag3 := bn, pending := pend, tag3Ans := t3 } :=
      fun bn pend t3 hp => ⟨hi.hcons, hi.hsv, hi.hnv, hi.hrLo, hi.hftsSigned, hi.hwotsSigned, hi.hwotsRawPatch, hp⟩
    unfold blindRecordBad; dsimp only
    cases h0 : frame q with
    | some p0 =>
      rcases p0 with ⟨s, xs⟩; dsimp only
      have hpendPar : ∀ g ∈ (match firstUndisclosedIdx st.sd st.sw 0 (parents s) with
          | none => st.pending
          | some (i, u) => match xs[i]? with
            | none => st.pending
            | some nd_i => match u with
              | .inl sd => .seed sd (nodeLo nd_i) :: st.pending
              | .inr sPar => .site sPar nd_i :: st.pending),
          PendingUnsampled st g := by
        cases hfu : firstUndisclosedIdx st.sd st.sw 0 (parents s) with
        | none => exact hi.hpending
        | some p =>
          rcases p with ⟨i, u⟩; dsimp only
          have hnotDis : ¬ Disclosed st.sd st.sw u := (firstUndisclosedIdx_eq_some _ _ _ _ _ _ hfu).2.2.2.2
          cases xs[i]? with
          | none => exact hi.hpending
          | some nd_i =>
            cases u with
            | inl sd =>
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hrest
              · exact Option.not_isSome_iff_eq_none.mp (fun h => hnotDis ((hi.hsv sd).mp h))
              · exact hi.hpending g hrest
            | inr sPar =>
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hrest
              · exact Option.not_isSome_iff_eq_none.mp (fun h => hnotDis ((hi.hnv sPar).mp h))
              · exact hi.hpending g hrest
      split_ifs with htop
      · exact hmk _ _ _ hpendPar
      · cases hnv : st.nvMap s with
        | some nd_s => exact hmk _ _ _ hpendPar
        | none =>
          apply hmk; intro g hg
          rcases List.mem_cons.mp hg with rfl | hrest
          · exact hnv
          · exact hpendPar g hrest
    | none =>
      split_ifs with h1 h2
      · apply hmk; intro g hg
        rcases List.mem_cons.mp hg with rfl | hrest
        · trivial
        · exact hi.hpending g hrest
      · apply hmk; intro g hg
        rcases List.mem_cons.mp hg with rfl | hrest
        · trivial
        · exact hi.hpending g hrest
      · cases h3 : hMsgFrame q with
        | some p3 =>
          rcases p3 with ⟨c, r, msg⟩; dsimp only
          apply hmk; intro g hg
          split_ifs at hg with hm
          · exact hi.hpending g hg
          · rcases List.mem_cons.mp hg with rfl | hrest
            · exact Option.not_isSome_iff_eq_none.mp (fun h => hm ((hi.hrLo msg).mp h))
            · exact hi.hpending g hrest
        | none =>
          cases h4 : wotsFrame q with
          | some p4 =>
            rcases p4 with ⟨w, c, nd⟩; dsimp only
            apply hmk; intro g hg
            split_ifs at hg with hsw
            · rcases List.mem_cons.mp hg with rfl | hrest
              · have hnd := not_disclosed_honestMsgSite hi.hcons hsw
                exact Option.not_isSome_iff_eq_none.mp (fun h => hnd ((hi.hnv (honestMsgSite w)).mp h))
              · exact hi.hpending g hrest
            · exact hi.hpending g hg
          | none => exact hmk _ _ _ hi.hpending
  · -- DetDom (blindRecordBad st q y) (recordBadDet ω detSt q y) ω
    unfold blindRecordBad recordBadDet
    rw [if_neg hnotSeen]; dsimp only
    cases h0 : frame q with
    | some p0 =>
      rcases p0 with ⟨s, xs⟩; dsimp only
      have hpendSub : ∀ g ∈ st.pending, g ∈ (match firstUndisclosedIdx st.sd st.sw 0 (parents s) with
          | none => st.pending
          | some (i, u) => match xs[i]? with
            | none => st.pending
            | some nd_i => match u with
              | .inl sd => .seed sd (nodeLo nd_i) :: st.pending
              | .inr sPar => .site sPar nd_i :: st.pending) := by
        intro g hg
        cases firstUndisclosedIdx st.sd st.sw 0 (parents s) with
        | none => exact hg
        | some p =>
          rcases p with ⟨i, u⟩; dsimp only
          cases xs[i]? with
          | none => exact hg
          | some nd_i => cases u <;> exact List.mem_cons_of_mem _ hg
      have hparImp : (match firstUndisclosedIdx detSt.sd detSt.sw 0 (parents s) with
          | none => false
          | some (i, u) => decide (xs[i]? = some (labelNode ω.v u))) = true →
          (match firstUndisclosedIdx st.sd st.sw 0 (parents s) with
            | none => st.pending
            | some (i, u) => match xs[i]? with
              | none => st.pending
              | some nd_i => match u with
                | .inl sd => .seed sd (nodeLo nd_i) :: st.pending
                | .inr sPar => .site sPar nd_i :: st.pending).any (pendingHit ω) = true := by
        rw [hd.hsd, hd.hsw]
        cases hfu : firstUndisclosedIdx st.sd st.sw 0 (parents s) with
        | none => intro h; cases h
        | some p =>
          rcases p with ⟨i, u⟩; dsimp only
          intro h; have hget := of_decide_eq_true h
          rw [hget]; dsimp only
          cases u with
          | inl sd =>
            apply List.any_eq_true.mpr
            refine ⟨.seed sd (nodeLo (labelNode ω.v (.inl sd))), List.mem_cons_self, ?_⟩
            simp [pendingHit, labelNode, seedNode, nodeLo_mkNode]
          | inr sPar =>
            apply List.any_eq_true.mpr
            refine ⟨.site sPar (labelNode ω.v (.inr sPar)), List.mem_cons_self, ?_⟩
            simp [pendingHit, labelNode]
      split_ifs with htop
      · subst htop
        refine ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, ?_, hd.htag3, fun p hp => ?_⟩
        · intro hbad
          rcases Bool.or_eq_true_iff.mp hbad with h12 | hout
          · rcases Bool.or_eq_true_iff.mp h12 with hprev | hpar
            · rcases Bool.or_eq_true_iff.mp (hd.hbad hprev) with hnt | hpe
              · simp [hnt]
              · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hpe
                have hany := List.any_eq_true.mpr ⟨g, hpendSub g hg, hgh⟩
                simp [hany]
            · simp [hparImp hpar]
          · have hm := of_decide_eq_true hout
            unfold matchesSite at hm; rw [if_pos rfl] at hm
            have hdisTop : Disclosed st.sd st.sw (.inr topRootSite) := Or.inl rfl
            obtain ⟨topNd, htopNd⟩ := Option.isSome_iff_exists.mp ((hi.hnv topRootSite).mpr hdisTop)
            have hnvTop : ω.v.nv topRootSite = topNd := by simp [ω, extendSecrets, htopNd]
            rw [hnvTop, nodeLo_nz] at hm
            simp [htopNd, hm]
        · rcases hd.htag4 p hp with hnt | hne
          · exact Or.inl (by simp [hnt])
          · exact Or.inr hne
      · cases hnv : st.nvMap s with
        | some nd_s =>
          refine ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, ?_, hd.htag3, fun p hp => ?_⟩
          · intro hbad
            rcases Bool.or_eq_true_iff.mp hbad with h12 | hout
            · rcases Bool.or_eq_true_iff.mp h12 with hprev | hpar
              · rcases Bool.or_eq_true_iff.mp (hd.hbad hprev) with hnt | hpe
                · simp [hnt]
                · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hpe
                  have hany := List.any_eq_true.mpr ⟨g, hpendSub g hg, hgh⟩
                  simp [hany]
              · simp [hparImp hpar]
            · have hm := of_decide_eq_true hout
              unfold matchesSite at hm; rw [if_neg htop] at hm
              have hnvS : ω.v.nv s = nd_s := by simp [ω, extendSecrets, hnv]
              rw [siteVal, hnvS] at hm; simp [hm]
          · rcases hd.htag4 p hp with hnt | hne
            · exact Or.inl (by simp [hnt])
            · exact Or.inr hne
        | none =>
          refine ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, ?_, hd.htag3, hd.htag4⟩
          intro hbad
          rcases Bool.or_eq_true_iff.mp hbad with h12 | hout
          · rcases Bool.or_eq_true_iff.mp h12 with hprev | hpar
            · rcases Bool.or_eq_true_iff.mp (hd.hbad hprev) with hnt | hpe
              · simp [hnt]
              · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hpe
                simp only [Bool.or_eq_true]; right
                exact List.any_eq_true.mpr ⟨g, List.mem_cons_of_mem _ (hpendSub g hg), hgh⟩
            · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp (hparImp hpar)
              simp only [Bool.or_eq_true]; right
              exact List.any_eq_true.mpr ⟨g, List.mem_cons_of_mem _ hg, hgh⟩
          · have hm := of_decide_eq_true hout
            unfold matchesSite at hm; rw [if_neg htop] at hm
            simp only [Bool.or_eq_true]; right
            exact List.any_eq_true.mpr ⟨PendingGuess.site s (nz (siteNarrow s) (ansNode y)), List.mem_cons_self,
              by simp [pendingHit, hm]⟩
    | none =>
      split_ifs with h1 h2
      · refine ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, ?_, hd.htag3, hd.htag4⟩
        intro hbad
        rcases Bool.or_eq_true_iff.mp hbad with hprev | hsk
        · rcases Bool.or_eq_true_iff.mp (hd.hbad hprev) with hnt | hpe
          · simp [hnt]
          · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hpe
            simp only [Bool.or_eq_true]; right
            exact List.any_eq_true.mpr ⟨g, List.mem_cons_of_mem _ hg, hgh⟩
        · have heq := of_decide_eq_true hsk
          simp only [Bool.or_eq_true]; right
          exact List.any_eq_true.mpr ⟨PendingGuess.skSeed (extractSkSeed q), List.mem_cons_self, by simp [pendingHit, heq]⟩
      · refine ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, ?_, hd.htag3, hd.htag4⟩
        intro hbad
        rcases Bool.or_eq_true_iff.mp hbad with hprev | hsk
        · rcases Bool.or_eq_true_iff.mp (hd.hbad hprev) with hnt | hpe
          · simp [hnt]
          · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hpe
            simp only [Bool.or_eq_true]; right
            exact List.any_eq_true.mpr ⟨g, List.mem_cons_of_mem _ hg, hgh⟩
        · have heq := of_decide_eq_true hsk
          simp only [Bool.or_eq_true]; right
          exact List.any_eq_true.mpr ⟨PendingGuess.skPrf (extractSkPrf q), List.mem_cons_self, by simp [pendingHit, heq]⟩
      · cases h3 : hMsgFrame q with
        | some p3 =>
          rcases p3 with ⟨c, r, msg⟩; dsimp only
          refine ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, ?_, ?_, hd.htag4⟩
          · intro hbad
            rcases Bool.or_eq_true_iff.mp hbad with hprev | h3b
            · rcases Bool.or_eq_true_iff.mp (hd.hbad hprev) with hnt | hpe
              · simp [hnt]
              · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hpe
                have hg' : g ∈ (if msg ∉ st.signedMsgs then PendingGuess.rLo msg r :: st.pending else st.pending) := by
                  split_ifs
                  · exact hg
                  · exact List.mem_cons_of_mem _ hg
                simp only [Bool.or_eq_true]; right
                exact List.any_eq_true.mpr ⟨g, hg', hgh⟩
            · obtain ⟨hm, hr⟩ := of_decide_eq_true h3b
              rw [hd.hsm] at hm
              simp only [Bool.or_eq_true]; right
              exact List.any_eq_true.mpr ⟨PendingGuess.rLo msg r, by rw [if_pos hm]; exact List.mem_cons_self, by simp [pendingHit, hr]⟩
          · intro y' hy'
            rcases List.mem_cons.mp hy' with rfl | hrest
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hd.htag3 y' hrest)
        | none =>
          cases h4 : wotsFrame q with
          | some p4 =>
            rcases p4 with ⟨w, c, nd⟩; dsimp only
            obtain ⟨tgt, htgt⟩ := Option.isSome_iff_exists.mp (hwotsTgt w c nd h4)
            refine ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, ?_, hd.htag3, ?_⟩
            · intro hbad
              rcases Bool.or_eq_true_iff.mp hbad with hprev | h4b
              · rcases Bool.or_eq_true_iff.mp (hd.hbad hprev) with hnt | hpe
                · simp [hnt]
                · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hpe
                  have hg' : g ∈ (if st.sw w = none then PendingGuess.site (honestMsgSite w) nd :: st.pending else st.pending) := by
                    split_ifs
                    · exact List.mem_cons_of_mem _ hg
                    · exact hg
                  simp only [Bool.or_eq_true]; right
                  exact List.any_eq_true.mpr ⟨g, hg', hgh⟩
              · obtain ⟨hsw, hnd⟩ := of_decide_eq_true h4b
                rw [hd.hsw] at hsw
                simp only [Bool.or_eq_true]; right
                exact List.any_eq_true.mpr ⟨PendingGuess.site (honestMsgSite w) nd, by rw [if_pos hsw]; exact List.mem_cons_self,
                  by simp [pendingHit, hnd, siteVal_honestMsgSite]⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hrest
              · by_cases hdec : decodeWots w.l.val y = some tgt.1
                · exact Or.inl (by simp [htgt, hdec])
                · exact Or.inr ⟨tgt, htgt, hdec⟩
              · rcases hd.htag4 p hrest with hnt | hne
                · exact Or.inl (by simp [hnt])
                · exact Or.inr hne
          | none =>
            exact ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, hd.hbad, hd.htag3, hd.htag4⟩

private def dummySecrets (mFts mWots : Nat) : FullSecrets mFts mWots :=
  { sk := 0, v := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩, rLo := fun _ => 0, rHi := fun _ => 0,
    ftsRaw := fun _ _ => 0, wotsRaw := fun _ _ => 0 }

private theorem ensureWotsTgt_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState) (w : WotsLeaf)
    (hi : BlindInv st) (hd : ∀ ωRest, DetDom st (detSt (extendSecrets st ωRest)) (extendSecrets st ωRest))
    (kDet : FullSecrets mFts mWots → ProbComp Bool)
    (kBlind : BlindState mFts mWots → ValidWots w.l.val → ProbComp Bool)
    (hk : ∀ st' (tgt : ValidWots w.l.val), BlindInv st' →
      st'.wotsTgtMap w = some tgt →
      st'.nvMap = st.nvMap → st'.wotsRawMap = st.wotsRawMap → st'.ftsMap = st.ftsMap →
      st'.sd = st.sd → st'.sw = st.sw → st'.signedMsgs = st.signedMsgs →
      st'.log = st.log → st'.cache = st.cache →
      (∀ ωRest, DetDom st' (detSt (extendSecrets st' ωRest)) (extendSecrets st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extendSecrets st' ωRest)] ≤
      Pr[= true | kBlind st' tgt]) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extendSecrets st ωRest)] ≤
    Pr[= true | ensureWotsTgt st w >>= fun r => kBlind r.2 r.1] := by
  unfold ensureWotsTgt
  cases ht : st.wotsTgtMap w with
  | some tgt =>
    simp only [pure_bind]
    exact hk st tgt hi ht rfl rfl rfl rfl rfl rfl rfl rfl hd
  | none =>
    have hnoneRaw : st.wotsRawMap w = none := by
      cases hr : st.wotsRawMap w with
      | none => rfl
      | some raw =>
        obtain ⟨tgt, htgt, _⟩ := hi.hwotsRawPatch w raw hr
        rw [ht] at htgt; cases htgt
    rw [← probOutput_evalSPMF, ← absorb_wotsTgt hD st w hnoneRaw ht kDet, probOutput_evalSPMF]
    simp only [bind_assoc, pure_bind]
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    apply ENNReal.tsum_le_tsum; intro tgt
    apply mul_le_mul' le_rfl
    set st' : BlindState mFts mWots := { st with wotsTgtMap := Function.update st.wotsTgtMap w (some tgt) }
    have hi' : BlindInv st' := by
      refine ⟨hi.hcons, hi.hsv, hi.hnv, hi.hrLo, hi.hftsSigned, ?_, ?_, hi.hpending⟩
      · intro w' ctr0 cw0 hsw'
        obtain ⟨raw, tgt0, hraw, htgt0, hfs, hcw⟩ := hi.hwotsSigned w' ctr0 cw0 hsw'
        have hne : w' ≠ w := fun he => by subst he; rw [ht] at htgt0; cases htgt0
        exact ⟨raw, tgt0, hraw, by simp [st', Function.update_of_ne hne, htgt0], hfs, hcw⟩
      · intro w' raw hraw
        obtain ⟨tgt0, htgt0, hfs⟩ := hi.hwotsRawPatch w' raw hraw
        have hne : w' ≠ w := fun he => by subst he; rw [ht] at htgt0; cases htgt0
        exact ⟨tgt0, by simp [st', Function.update_of_ne hne, htgt0], hfs⟩
    have hd' : ∀ ωR, DetDom st' (detSt (extendSecrets st' ωR)) (extendSecrets st' ωR) := by
      intro ωR
      have hExt := extendSecrets_wotsTgt_update_of_none st w hnoneRaw ht tgt ωR
      have hd0 := hd { ωR with wotsRaw := Function.update ωR.wotsRaw w (patchWotsPrefix w mWots (ωR.wotsRaw w) tgt) }
      rw [← hExt] at hd0
      refine ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, hd0.hbad, hd0.htag3, fun p hp => ?_⟩
      rcases hd0.htag4 p hp with hnt | ⟨tgt0, htgt0, hne0⟩
      · exact Or.inl hnt
      · have hne : p.1 ≠ w := fun he => by subst he; rw [ht] at htgt0; cases htgt0
        exact Or.inr ⟨tgt0, by simp [st', Function.update_of_ne hne, htgt0], hne0⟩
    exact hk st' tgt hi' (by simp [st']) rfl rfl rfl rfl rfl rfl rfl rfl hd'

private theorem ensureWotsRaw_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState) (w : WotsLeaf)
    (hi : BlindInv st) (hd : ∀ ωRest, DetDom st (detSt (extendSecrets st ωRest)) (extendSecrets st ωRest))
    (kDet : FullSecrets mFts mWots → ProbComp Bool)
    (kBlind : (Fin mWots → BitVec 256) × BlindState mFts mWots → ProbComp Bool)
    (hk : ∀ st' raw, BlindInv st' →
      st'.wotsRawMap w = some raw →
      st'.ftsMap = st.ftsMap →
      st'.sd = st.sd → st'.sw = st.sw → st'.signedMsgs = st.signedMsgs → st'.log = st.log →
      st'.cache = st.cache →
      (∀ w' raw', st.wotsRawMap w' = some raw' → st'.wotsRawMap w' = some raw') →
      (∀ ωRest, DetDom st' (detSt (extendSecrets st' ωRest)) (extendSecrets st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extendSecrets st' ωRest)] ≤
      Pr[= true | kBlind (raw, st')]) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extendSecrets st ωRest)] ≤
    Pr[= true | ensureWotsRaw st w >>= kBlind] := by
  unfold ensureWotsRaw
  cases hr : st.wotsRawMap w with
  | some raw =>
    simp only [pure_bind]
    exact hk st raw hi hr rfl rfl rfl rfl rfl rfl (fun _ _ h => h) hd
  | none =>
    simp only [bind_assoc, pure_bind]
    apply ensureWotsTgt_step hD st detSt w hi hd kDet
      (fun st1 tgt => sampleVec mWots >>= fun raw0 =>
        let raw := patchWotsPrefix w mWots raw0 tgt
        kBlind (raw, { st1 with wotsRawMap := Function.update st1.wotsRawMap w (some raw) }))
    intro st1 tgt hi1 htgt1 _ hraw1 hfts1 hsd1 hsw1 hsm1 hlog1 hcache1 hd1
    have hnone1 : st1.wotsRawMap w = none := hraw1 ▸ hr
    rw [← probOutput_evalSPMF, ← absorb_wotsRaw_of_tgt hD st1 w hnone1 tgt htgt1 kDet, probOutput_evalSPMF]
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    apply ENNReal.tsum_le_tsum; intro raw0
    apply mul_le_mul' le_rfl
    set raw := patchWotsPrefix w mWots raw0 tgt
    set st2 : BlindState mFts mWots := { st1 with wotsRawMap := Function.update st1.wotsRawMap w (some raw) }
    have hi2 : BlindInv st2 := by
      refine ⟨hi1.hcons, hi1.hsv, hi1.hnv, hi1.hrLo, hi1.hftsSigned, ?_, ?_, hi1.hpending⟩
      · intro w' ctr0 cw0 hsw'
        obtain ⟨r', t', hr', ht', hfs', hcw'⟩ := hi1.hwotsSigned w' ctr0 cw0 hsw'
        have hne : w' ≠ w := fun he => by subst he; rw [hnone1] at hr'; cases hr'
        exact ⟨r', t', by simp [st2, Function.update_of_ne hne, hr'], ht', hfs', hcw'⟩
      · intro w' r' hr'
        by_cases he : w' = w
        · subst he
          simp only [st2, Function.update_self, Option.some.injEq] at hr'
          subst hr'
          refine ⟨tgt, htgt1, fun c cw hfs => ?_⟩
          have hvp : vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val) raw =
              patchAt (decodeValidWots w'.l.val) (reencodeWots w'.l.val) (htSearchCap mWots w'.l.val)
                (vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val) raw0) tgt :=
            vecPrefix_vecPatch _ _ _ _
          rw [hvp, firstSome_decodeWots_eq_map,
              firstSome_patchAt (decodeValidWots w'.l.val) (reencodeWots w'.l.val) (decodeValidWots_reencodeWots w'.l.val)] at hfs
          cases hfv : firstSome (decodeValidWots w'.l.val) (htSearchCap mWots w'.l.val)
              (vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val) raw0) with
          | none => rw [hfv] at hfs; cases hfs
          | some p =>
            rw [hfv] at hfs
            simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hfs
            exact (Prod.mk.inj hfs).2.symm
        · simp only [st2, Function.update_of_ne he] at hr'
          exact hi1.hwotsRawPatch w' r' hr'
    have hd2 : ∀ ωR, DetDom st2 (detSt (extendSecrets st2 ωR)) (extendSecrets st2 ωR) := by
      intro ωR
      have hExt := extendSecrets_wotsRaw_update_of_tgt st1 w hnone1 tgt htgt1 raw0 ωR
      have hd0 := hd1 { ωR with wotsRaw := Function.update ωR.wotsRaw w raw0 }
      rw [← hExt] at hd0
      exact ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
    refine hk st2 raw hi2 (by simp [st2]) hfts1 hsd1 hsw1 hsm1 hlog1 hcache1 ?_ hd2
    intro w' r' hr'
    have hne : w' ≠ w := fun he => by subst he; rw [hr] at hr'; cases hr'
    simp [st2, Function.update_of_ne hne, hraw1, hr']

private theorem blindQuery_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState) (q : Query)
    (hi : BlindInv st) (hd : ∀ ωRest, DetDom st (detSt (extendSecrets st ωRest)) (extendSecrets st ωRest))
    (kDet : FullSecrets mFts mWots → (BitVec 256 × DetState) × QueryCache HashSpec → ProbComp Bool)
    (kBlind : BlindState mFts mWots → BitVec 256 → ProbComp Bool)
    (hk : ∀ st' (detSt' : FullSecrets mFts mWots → DetState) ans, BlindInv st' →
      (∀ ωRest, DetDom st' (detSt' (extendSecrets st' ωRest)) (extendSecrets st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
        kDet (extendSecrets st' ωRest) ((ans, detSt' (extendSecrets st' ωRest)), st'.cache)] ≤
      Pr[= true | kBlind st' ans]) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
      (simulateQ shared (detachedQuery (extendSecrets st ωRest) (detSt (extendSecrets st ωRest)) q)).run st.cache >>=
        kDet (extendSecrets st ωRest)] ≤
    Pr[= true | blindQuery st q >>= fun r => kBlind r.2 r.1] := by
  classical
  unfold blindQuery
  cases hba : blindAllowed st q with
  | some act =>
    unfold blindAllowed at hba
    cases h0 : frame q with
    | some p0 =>
      rcases p0 with ⟨s, xs⟩
      rw [h0] at hba; dsimp only at hba
      split_ifs at hba with hcond
      injection hba with hact; subst hact
      have hdisS : Disclosed st.sd st.sw (.inr s) := disclosed_upward st.sd st.sw s hcond.2
      obtain ⟨ndS, hndS⟩ := Option.isSome_iff_exists.mp ((hi.hnv s).mpr hdisS)
      have hallAns : ∀ (st1 : BlindState mFts mWots) (ωRest : FullSecrets mFts mWots),
          st1.svMap = st.svMap → st1.nvMap = st.nvMap →
          st1.sd = st.sd → st1.sw = st.sw →
          DetDom st1 (detSt (extendSecrets st1 ωRest)) (extendSecrets st1 ωRest) →
          allowedAns (extendSecrets st1 ωRest) (detSt (extendSecrets st1 ωRest)) q =
            some (combineSiteAns ndS ((extendSecrets st1 ωRest).v.nh s)) := by
        intro st1 ωRest hsv1 hnv1 hsd1 hsw1 hd1
        have hxs : xs = (parents s).map (labelNode (extendSecrets st1 ωRest).v) := by
          rw [hcond.1]; apply List.map_congr_left; intro u hu
          cases u with
          | inl sd =>
            obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hi.hsv sd).mpr (hcond.2 (.inl sd) hu))
            simp [labelNode, partialCircuitVals, extendSecrets, hsv1, hx]
          | inr s' =>
            obtain ⟨nd', hnd'⟩ := Option.isSome_iff_exists.mp ((hi.hnv s').mpr (hcond.2 (.inr s') hu))
            simp [labelNode, siteVal, partialCircuitVals, extendSecrets, hnv1, hnd']
        unfold allowedAns; rw [h0]; dsimp only
        rw [hd1.hsd, hd1.hsw, hsd1, hsw1, if_pos ⟨hxs, hcond.2⟩]
        simp [extendSecrets, hnv1, hndS]
      unfold ensureNh; simp only [bind_assoc, pure_bind]
      cases hnh : st.nhMap s with
      | some nh =>
        simp only [pure_bind, hndS, Option.getD_some]
        have hrew : ∀ ωRest,
            (simulateQ shared (detachedQuery (extendSecrets st ωRest) (detSt (extendSecrets st ωRest)) q)).run st.cache >>=
              kDet (extendSecrets st ωRest) =
            kDet (extendSecrets st ωRest) ((combineSiteAns ndS nh, detSt (extendSecrets st ωRest)), st.cache) := by
          intro ωRest
          have hal := hallAns st ωRest rfl rfl rfl rfl (hd ωRest)
          have hnhEq : (extendSecrets st ωRest).v.nh s = nh := by simp [extendSecrets, hnh]
          rw [hnhEq] at hal
          unfold detachedQuery; rw [hal]; simp
        simp_rw [hrew]
        exact hk st detSt (combineSiteAns ndS nh) hi hd
      | none =>
        simp only [hndS, Option.getD_some, bind_assoc, pure_bind]
        rw [← probOutput_evalSPMF, ← absorb_nh hD st s hnh
          (fun ω => (simulateQ shared (detachedQuery ω (detSt ω) q)).run st.cache >>= kDet ω), probOutput_evalSPMF]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum; intro nh
        apply mul_le_mul' le_rfl
        set st1 : BlindState mFts mWots := { st with nhMap := Function.update st.nhMap s (some nh) }
        have hi1 : BlindInv st1 := ⟨hi.hcons, hi.hsv, hi.hnv, hi.hrLo, hi.hftsSigned, hi.hwotsSigned, hi.hwotsRawPatch, hi.hpending⟩
        have hd1 : ∀ ωR, DetDom st1 (detSt (extendSecrets st1 ωR)) (extendSecrets st1 ωR) := by
          intro ωR
          have hExt := extendSecrets_nh_update_of_none st s hnh nh ωR
          have hd0 := hd { ωR with v := { ωR.v with nh := Function.update ωR.v.nh s nh } }
          rw [← hExt] at hd0
          exact ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
        have hrew : ∀ ωR,
            (simulateQ shared (detachedQuery (extendSecrets st1 ωR) (detSt (extendSecrets st1 ωR)) q)).run st1.cache >>=
              kDet (extendSecrets st1 ωR) =
            kDet (extendSecrets st1 ωR) ((combineSiteAns ndS nh, detSt (extendSecrets st1 ωR)), st1.cache) := by
          intro ωR
          have hal := hallAns st1 ωR rfl rfl rfl rfl (hd1 ωR)
          have hnhEq : (extendSecrets st1 ωR).v.nh s = nh := by simp [st1, extendSecrets]
          rw [hnhEq] at hal
          unfold detachedQuery; rw [hal]; simp
        change Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωR =>
          (simulateQ shared (detachedQuery (extendSecrets st1 ωR) (detSt (extendSecrets st1 ωR)) q)).run st1.cache >>=
            kDet (extendSecrets st1 ωR)] ≤ _
        simp_rw [hrew]
        exact hk st1 detSt (combineSiteAns ndS nh) hi1 hd1
    | none =>
      rw [h0] at hba
      cases h3 : hMsgFrame q with
      | some p3 =>
        rcases p3 with ⟨c, r, msg⟩
        rw [h3] at hba; dsimp only at hba
        cases hfts : st.ftsMap msg with
        | none => rw [hfts] at hba; cases hba
        | some raw =>
          rw [hfts] at hba; dsimp only at hba
          split_ifs at hba with hcond
          injection hba with hact; subst hact
          simp only [pure_bind]
          have hrew : ∀ ωR,
              (simulateQ shared (detachedQuery (extendSecrets st ωR) (detSt (extendSecrets st ωR)) q)).run st.cache >>=
                kDet (extendSecrets st ωR) =
              kDet (extendSecrets st ωR) ((raw ⟨c, hcond.2.2.1⟩, detSt (extendSecrets st ωR)), st.cache) := by
            intro ωR
            have hal : allowedAns (extendSecrets st ωR) (detSt (extendSecrets st ωR)) q = some (raw ⟨c, hcond.2.2.1⟩) := by
              unfold allowedAns; rw [h0, h3]; dsimp only
              have hftsEq : (extendSecrets st ωR).ftsRaw msg = raw := by simp [extendSecrets, hfts]
              have hrEq : (extendSecrets st ωR).rLo msg = r := by simp [extendSecrets, hcond.2.1]
              have hok : msg ∈ (detSt (extendSecrets st ωR)).signedMsgs ∧
                  r = (extendSecrets st ωR).rLo msg ∧
                  inSearchPrefix decodeHMsg mFts ((extendSecrets st ωR).ftsRaw msg) c :=
                ⟨(hd ωR).hsm.symm ▸ hcond.1, hrEq.symm, hftsEq.symm ▸ hcond.2.2⟩
              rw [dif_pos hok]; simp [hftsEq]
            unfold detachedQuery; rw [hal]; simp
          simp_rw [hrew]
          exact hk st detSt (raw ⟨c, hcond.2.2.1⟩) hi hd
      | none =>
        rw [h3] at hba
        cases h4 : wotsFrame q with
        | none => rw [h4] at hba; cases hba
        | some p4 =>
          rcases p4 with ⟨w, c, nd⟩
          rw [h4] at hba; dsimp only at hba
          cases hraw : st.wotsRawMap w with
          | none => rw [hraw] at hba; cases hba
          | some raw =>
            rw [hraw] at hba; dsimp only at hba
            split_ifs at hba with hcond
            injection hba with hact; subst hact
            simp only [pure_bind]
            have hrew : ∀ ωR,
                (simulateQ shared (detachedQuery (extendSecrets st ωR) (detSt (extendSecrets st ωR)) q)).run st.cache >>=
                  kDet (extendSecrets st ωR) =
                kDet (extendSecrets st ωR) ((raw ⟨c, lt_of_lt_of_le hcond.2.2.1 (htSearchCap_le mWots w.l.val)⟩, detSt (extendSecrets st ωR)), st.cache) := by
              intro ωR
              have hal : allowedAns (extendSecrets st ωR) (detSt (extendSecrets st ωR)) q = some (raw ⟨c, lt_of_lt_of_le hcond.2.2.1 (htSearchCap_le mWots w.l.val)⟩) := by
                unfold allowedAns; rw [h0, h3, h4]; dsimp only
                have hrawEq : (extendSecrets st ωR).wotsRaw w = raw := by simp [extendSecrets, hraw]
                have hndEq : (extendSecrets st ωR).v.nv (honestMsgSite w) = nd := by simp [extendSecrets, hcond.2.1]
                have hok : ((detSt (extendSecrets st ωR)).sw w).isSome = true ∧
                    nd = (extendSecrets st ωR).v.nv (honestMsgSite w) ∧
                    inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val)
                      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) ((extendSecrets st ωR).wotsRaw w)) c :=
                  ⟨(hd ωR).hsw.symm ▸ hcond.1, hndEq.symm, hrawEq.symm ▸ hcond.2.2⟩
                rw [dif_pos hok]; simp [hrawEq]
              unfold detachedQuery; rw [hal]; simp
            simp_rw [hrew]
            exact hk st detSt (raw ⟨c, lt_of_lt_of_le hcond.2.2.1 (htSearchCap_le mWots w.l.val)⟩) hi hd
  | none =>
    have hnoneDet : ∀ (st1 : BlindState mFts mWots) (ωR : FullSecrets mFts mWots),
        BlindInv st1 → DetDom st1 (detSt (extendSecrets st1 ωR)) (extendSecrets st1 ωR) →
        blindAllowed st1 q = none →
        (simulateQ shared (detachedQuery (extendSecrets st1 ωR) (detSt (extendSecrets st1 ωR)) q)).run st1.cache =
          match st1.cache q with
          | some y => pure ((y, recordBadDet (extendSecrets st1 ωR) (detSt (extendSecrets st1 ωR)) q y), st1.cache)
          | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              pure ((y, recordBadDet (extendSecrets st1 ωR) (detSt (extendSecrets st1 ωR)) q y), st1.cache.cacheQuery q y) := by
      intro st1 ωR hi1 hd1 hba1
      have halNone := (blindAllowed_none_iff hi1 hd1 q).mp hba1
      unfold detachedQuery; rw [halNone]
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change ((HashSpec.randomOracle q).run st1.cache >>= fun p =>
        (simulateQ shared (pure (p.1, recordBadDet (extendSecrets st1 ωR) (detSt (extendSecrets st1 ωR)) q p.1))).run p.2) = _
      rw [randomOracle.run_eq]
      cases hc : st1.cache q with
      | some y => simp
      | none => simp
    cases hc : st.cache q with
    | some y =>
      simp only [pure_bind]
      have hrew : ∀ ωR,
          (simulateQ shared (detachedQuery (extendSecrets st ωR) (detSt (extendSecrets st ωR)) q)).run st.cache >>=
            kDet (extendSecrets st ωR) =
          kDet (extendSecrets st ωR) ((y, detSt (extendSecrets st ωR)), st.cache) := by
        intro ωR
        rw [hnoneDet st ωR hi (hd ωR) hba, hc, pure_bind]
        have hseen : q ∈ (detSt (extendSecrets st ωR)).seenCase2 := ((hd ωR).hseen q).mpr (by simp [hc])
        have hrnoop : recordBadDet (extendSecrets st ωR) (detSt (extendSecrets st ωR)) q y = detSt (extendSecrets st ωR) := by
          unfold recordBadDet; rw [if_pos hseen]
        rw [hrnoop]
      simp_rw [hrew]
      exact hk st detSt y hi hd
    | none =>
      have hmiss : ∀ (st1 : BlindState mFts mWots),
          BlindInv st1 → st1.cache = st.cache →
          (∀ ωR, DetDom st1 (detSt (extendSecrets st1 ωR)) (extendSecrets st1 ωR)) →
          blindAllowed st1 q = none →
          (∀ w c nd, wotsFrame q = some (w, c, nd) → (st1.wotsTgtMap w).isSome) →
          Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωR =>
            (simulateQ shared (detachedQuery (extendSecrets st1 ωR) (detSt (extendSecrets st1 ωR)) q)).run st1.cache >>=
              kDet (extendSecrets st1 ωR)] ≤
          Pr[= true | ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => kBlind (blindRecordBad st1 q y) y] := by
        intro st1 hi1 hc1 hd1 hba1 htgt1
        have hrew : ∀ ωR,
            (simulateQ shared (detachedQuery (extendSecrets st1 ωR) (detSt (extendSecrets st1 ωR)) q)).run st1.cache >>=
              kDet (extendSecrets st1 ωR) =
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              kDet (extendSecrets st1 ωR)
                ((y, recordBadDet (extendSecrets st1 ωR) (detSt (extendSecrets st1 ωR)) q y), st1.cache.cacheQuery q y) := by
          intro ωR
          rw [hnoneDet st1 ωR hi1 (hd1 ωR) hba1, hc1, hc]
          simp only [bind_assoc, pure_bind]
        simp_rw [hrew]
        rw [← probOutput_evalSPMF, evalSPMF_bind_bind_swap (sampleFullSecrets mFts mWots D) ($ᵗ BitVec 256), probOutput_evalSPMF]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum; intro y
        apply mul_le_mul' le_rfl
        have hspec : ∀ ωR,
            extendSecrets (blindRecordBad st1 q y) ωR = extendSecrets st1 ωR ∧
            BlindInv (blindRecordBad st1 q y) ∧
            DetDom (blindRecordBad st1 q y)
              (recordBadDet (extendSecrets st1 ωR) (detSt (extendSecrets st1 ωR)) q y)
              (extendSecrets st1 ωR) :=
          fun ωR => blindRecordBad_spec hi1 (hd1 ωR) (hc1 ▸ hc) htgt1
        have hcacheEq : (blindRecordBad st1 q y).cache = st1.cache.cacheQuery q y := by
          unfold blindRecordBad; dsimp only
          cases frame q with
          | some p =>
            rcases p with ⟨s, xs⟩; dsimp only
            split_ifs
            · rfl
            · cases st1.nvMap s <;> rfl
          | none =>
            split_ifs
            · rfl
            · rfl
            · cases hMsgFrame q with
              | some _ => rfl
              | none => cases wotsFrame q with | some _ => rfl | none => rfl
        have hi2 : BlindInv (blindRecordBad st1 q y) := (hspec (dummySecrets mFts mWots)).2.1
        have hd2 : ∀ ωR, DetDom (blindRecordBad st1 q y)
            (recordBadDet (extendSecrets (blindRecordBad st1 q y) ωR)
              (detSt (extendSecrets (blindRecordBad st1 q y) ωR)) q y)
            (extendSecrets (blindRecordBad st1 q y) ωR) := by
          intro ωR; rw [(hspec ωR).1]; exact (hspec ωR).2.2
        have hEqL : ∀ ωR,
            kDet (extendSecrets st1 ωR)
              ((y, recordBadDet (extendSecrets st1 ωR) (detSt (extendSecrets st1 ωR)) q y), st1.cache.cacheQuery q y) =
            kDet (extendSecrets (blindRecordBad st1 q y) ωR)
              ((y, recordBadDet (extendSecrets (blindRecordBad st1 q y) ωR)
                (detSt (extendSecrets (blindRecordBad st1 q y) ωR)) q y), (blindRecordBad st1 q y).cache) := by
          intro ωR; rw [(hspec ωR).1, hcacheEq]
        simp_rw [hEqL]
        exact hk (blindRecordBad st1 q y) (fun ω => recordBadDet ω (detSt ω) q y) y hi2 hd2
      cases h4 : wotsFrame q with
      | none =>
        simp only [bind_assoc, pure_bind]
        exact hmiss st hi rfl hd hba (fun _ _ _ h => by rw [h4] at h; cases h)
      | some p4 =>
        rcases p4 with ⟨w, c, nd⟩; dsimp only
        simp only [bind_assoc, pure_bind]
        apply ensureWotsTgt_step hD st detSt w hi hd
          (fun ω => (simulateQ shared (detachedQuery ω (detSt ω) q)).run st.cache >>= kDet ω)
          (fun st1 _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => kBlind (blindRecordBad st1 q y) y)
        intro st1 tgt hi1 htgt1 hnv1 hraw1 hfts1 hsd1 hsw1 hsm1 hlog1 hc1 hd1
        have hba1 : blindAllowed st1 q = none := by
          have h0 : frame q = none := by
            cases hf : frame q with | none => rfl | some _ =>
              have := queryTag_eq_zero_of_frame hf; rw [queryTag_of_wotsFrame h4] at this; simp [TAG_H_WOTS, TAG_CIRCUIT] at this
          have h3 : hMsgFrame q = none := by
            cases hm : hMsgFrame q with | none => rfl | some _ =>
              have := queryTag_of_hMsgFrame hm; rw [queryTag_of_wotsFrame h4] at this; simp [TAG_H_WOTS, TAG_H_MSG] at this
          unfold blindAllowed at hba ⊢
          rw [h0, h3, h4] at hba ⊢; dsimp only at hba ⊢
          rw [hraw1]
          cases hraw : st.wotsRawMap w with
          | none => rfl
          | some raw =>
            rw [hraw] at hba; dsimp only at hba ⊢
            by_cases hcond : (st.sw w).isSome = true ∧ st.nvMap (honestMsgSite w) = some nd ∧
                inSearchPrefix (decodeWots w.l.val) (htSearchCap mWots w.l.val)
                  (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) c
            · rw [dif_pos hcond] at hba; cases hba
            · rw [dif_neg (by rw [hsw1, hnv1]; exact hcond)]
        rw [← hc1]
        exact hmiss st1 hi1 hc1 hd1 hba1 (fun w' _ _ hw' => by
          rw [h4] at hw'; injection hw' with hp; rw [← (Prod.mk.inj hp).1, htgt1]; rfl)

private theorem revealRLo_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState) (msg : Message)
    (hpend : ∀ g ∈ st.pending, PendingUnsampled st g)
    (hd : ∀ ωRest, DetDom st (detSt (extendSecrets st ωRest)) (extendSecrets st ωRest))
    (kDet : FullSecrets mFts mWots → ProbComp Bool)
    (kBlind : BitVec 128 × BlindState mFts mWots → ProbComp Bool)
    (hk : ∀ st' r,
      st'.rLoMap msg = some r →
      (∀ m, (st'.rLoMap m).isSome ↔ (st.rLoMap m).isSome ∨ m = msg) →
      st'.svMap = st.svMap → st'.nvMap = st.nvMap → st'.ftsMap = st.ftsMap →
      st'.wotsTgtMap = st.wotsTgtMap → st'.wotsRawMap = st.wotsRawMap →
      st'.sd = st.sd → st'.sw = st.sw → st'.signedMsgs = st.signedMsgs →
      st'.log = st.log → st'.cache = st.cache →
      (∀ g ∈ st'.pending, PendingUnsampled st' g) →
      (∀ ωRest, DetDom st' (detSt (extendSecrets st' ωRest)) (extendSecrets st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extendSecrets st' ωRest)] ≤
      Pr[= true | kBlind (r, st')]) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extendSecrets st ωRest)] ≤
    Pr[= true | revealRLo st msg >>= kBlind] := by
  unfold revealRLo
  cases hr : st.rLoMap msg with
  | some r =>
    simp only [pure_bind]
    refine hk st r hr (fun m => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpend hd
    by_cases hm : m = msg
    · subst hm; simp [hr]
    · simp [hm]
  | none =>
    rw [← probOutput_evalSPMF, ← absorb_rLo hD st msg hr kDet, probOutput_evalSPMF]
    simp only [bind_assoc, pure_bind]
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    apply ENNReal.tsum_le_tsum; intro r
    apply mul_le_mul' le_rfl
    let hit := st.pending.any fun g => match g with | .rLo m' v => decide (m' = msg ∧ v = r) | _ => false
    let pend' := st.pending.filter fun g => match g with | .rLo m' _ => decide (m' ≠ msg) | _ => true
    set st' : BlindState mFts mWots :=
      { st with rLoMap := Function.update st.rLoMap msg (some r), badNonTag3 := st.badNonTag3 || hit, pending := pend' }
    have hExt : ∀ ωR, extendSecrets st' ωR = extendSecrets { st with rLoMap := Function.update st.rLoMap msg (some r) } ωR :=
      fun _ => rfl
    simp_rw [← hExt]
    refine hk st' r (by simp [st']) (fun m => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
    · by_cases hm : m = msg
      · subst hm; simp [st']
      · simp [st', hm]
    · intro g hg
      obtain ⟨hg0, hflt⟩ := List.mem_filter.mp hg
      have hp0 := hpend g hg0
      cases g with
      | skSeed _ => trivial
      | skPrf _ => trivial
      | seed sd' _ => exact hp0
      | site s' _ => exact hp0
      | rLo m' _ =>
        have hne : m' ≠ msg := of_decide_eq_true hflt
        simp only [PendingUnsampled] at hp0 ⊢
        simp [st', Function.update_of_ne hne, hp0]
    · intro ωR
      have hExt2 := extendSecrets_rLo_update_of_none st msg hr r ωR
      have hd0 := hd { ωR with rLo := Function.update ωR.rLo msg r }
      rw [← hExt2, ← hExt ωR] at hd0
      refine ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, ?_, hd0.htag3, fun p hp => ?_⟩
      · intro hbad
        have h1 := hd0.hbad hbad
        have hrEq : (extendSecrets st' ωR).rLo msg = r := by simp [st', extendSecrets]
        have heq := revealRLo_pending_equiv st msg r (extendSecrets st' ωR) hrEq
        exact heq.trans h1
      · rcases hd0.htag4 p hp with hnt | hne
        · exact Or.inl (by simp [st', hnt])
        · exact Or.inr hne

private theorem revealLabel_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState) (u : Label)
    (hpend : ∀ g ∈ st.pending, PendingUnsampled st g)
    (hd : ∀ ωRest, DetDom st (detSt (extendSecrets st ωRest)) (extendSecrets st ωRest))
    (kDet : FullSecrets mFts mWots → ProbComp Bool)
    (kBlind : BlindState mFts mWots → ProbComp Bool)
    (hk : ∀ st',
      (∀ sd, (st'.svMap sd).isSome ↔ (st.svMap sd).isSome ∨ u = .inl sd) →
      (∀ s, (st'.nvMap s).isSome ↔ (st.nvMap s).isSome ∨ u = .inr s) →
      st'.rLoMap = st.rLoMap → st'.ftsMap = st.ftsMap →
      st'.wotsTgtMap = st.wotsTgtMap → st'.wotsRawMap = st.wotsRawMap →
      st'.sd = st.sd → st'.sw = st.sw → st'.signedMsgs = st.signedMsgs →
      st'.log = st.log → st'.cache = st.cache →
      (∀ g ∈ st'.pending, PendingUnsampled st' g) →
      (∀ ωRest, DetDom st' (detSt (extendSecrets st' ωRest)) (extendSecrets st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extendSecrets st' ωRest)] ≤
      Pr[= true | kBlind st']) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extendSecrets st ωRest)] ≤
    Pr[= true | revealLabel st u >>= kBlind] := by
  cases u with
  | inl sd =>
    dsimp only [revealLabel, revealSeed]
    cases hs : st.svMap sd with
    | some x =>
      dsimp only; simp only [pure_bind]
      refine hk st (fun sd' => ?_) (fun s' => by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl hpend hd
      by_cases he : sd' = sd
      · subst he; simp [hs]
      · simp [Ne.symm he]
    | none =>
      dsimp only
      rw [← probOutput_evalSPMF, ← absorb_sv hD st sd hs kDet, probOutput_evalSPMF]
      simp only [bind_assoc, pure_bind]
      rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum; intro x
      apply mul_le_mul' le_rfl
      let hit := st.pending.any fun g => match g with | .seed sd' v => decide (sd' = sd ∧ v = x) | _ => false
      let pend' := st.pending.filter fun g => match g with | .seed sd' _ => decide (sd' ≠ sd) | _ => true
      set st' : BlindState mFts mWots :=
        { st with svMap := Function.update st.svMap sd (some x), badNonTag3 := st.badNonTag3 || hit, pending := pend' }
      have hExt : ∀ ωR, extendSecrets st' ωR = extendSecrets { st with svMap := Function.update st.svMap sd (some x) } ωR :=
        fun _ => rfl
      simp_rw [← hExt]
      refine hk st' (fun sd' => ?_) (fun s' => by simp [st']) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
      · by_cases he : sd' = sd
        · subst he; simp [st']
        · simp [st', he, Ne.symm he]
      · intro g hg
        obtain ⟨hg0, hflt⟩ := List.mem_filter.mp hg
        have hp0 := hpend g hg0
        cases g with
        | skSeed _ => trivial
        | skPrf _ => trivial
        | seed sd' _ =>
          have hne : sd' ≠ sd := of_decide_eq_true hflt
          simp only [PendingUnsampled] at hp0 ⊢
          simp [st', Function.update_of_ne hne, hp0]
        | site s' _ => exact hp0
        | rLo m' _ => exact hp0
      · intro ωR
        have hExt2 := extendSecrets_sv_update_of_none st sd hs x ωR
        have hd0 := hd { ωR with v := { ωR.v with sv := Function.update ωR.v.sv sd x } }
        rw [← hExt2, ← hExt ωR] at hd0
        refine ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, ?_, hd0.htag3, fun p hp => ?_⟩
        · intro hbad
          have h1 := hd0.hbad hbad
          have hxEq : (extendSecrets st' ωR).v.sv sd = x := by simp [st', extendSecrets]
          exact (revealSeed_pending_equiv st sd x (extendSecrets st' ωR) hxEq).trans h1
        · rcases hd0.htag4 p hp with hnt | hne
          · exact Or.inl (by simp [st', hnt])
          · exact Or.inr hne
  | inr s =>
    dsimp only [revealLabel, revealSite]
    cases hn : st.nvMap s with
    | some nd =>
      dsimp only; simp only [pure_bind]
      refine hk st (fun sd' => by simp) (fun s' => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl hpend hd
      by_cases he : s' = s
      · subst he; simp [hn]
      · simp [Ne.symm he]
    | none =>
      dsimp only
      rw [← probOutput_evalSPMF, ← absorb_nv hD st s hn kDet, probOutput_evalSPMF]
      simp only [bind_assoc, pure_bind]
      rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum; intro nd
      apply mul_le_mul' le_rfl
      let hit := st.pending.any fun g => match g with | .site s' v => decide (s' = s ∧ v = nz (siteNarrow s) nd) | _ => false
      let pend' := st.pending.filter fun g => match g with | .site s' _ => decide (s' ≠ s) | _ => true
      set st' : BlindState mFts mWots :=
        { st with nvMap := Function.update st.nvMap s (some nd), badNonTag3 := st.badNonTag3 || hit, pending := pend' }
      have hExt : ∀ ωR, extendSecrets st' ωR = extendSecrets { st with nvMap := Function.update st.nvMap s (some nd) } ωR :=
        fun _ => rfl
      simp_rw [← hExt]
      refine hk st' (fun sd' => by simp [st']) (fun s' => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
      · by_cases he : s' = s
        · subst he; simp [st']
        · simp [st', he, Ne.symm he]
      · intro g hg
        obtain ⟨hg0, hflt⟩ := List.mem_filter.mp hg
        have hp0 := hpend g hg0
        cases g with
        | skSeed _ => trivial
        | skPrf _ => trivial
        | seed sd' _ => exact hp0
        | site s' _ =>
          have hne : s' ≠ s := of_decide_eq_true hflt
          simp only [PendingUnsampled] at hp0 ⊢
          simp [st', Function.update_of_ne hne, hp0]
        | rLo m' _ => exact hp0
      · intro ωR
        have hExt2 := extendSecrets_nv_update_of_none st s hn nd ωR
        have hd0 := hd { ωR with v := { ωR.v with nv := Function.update ωR.v.nv s nd } }
        rw [← hExt2, ← hExt ωR] at hd0
        refine ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, ?_, hd0.htag3, fun p hp => ?_⟩
        · intro hbad
          have h1 := hd0.hbad hbad
          have hndEq : (extendSecrets st' ωR).v.nv s = nd := by simp [st', extendSecrets]
          exact (revealSite_pending_equiv st s nd (extendSecrets st' ωR) hndEq).trans h1
        · rcases hd0.htag4 p hp with hnt | hne
          · exact Or.inl (by simp [st', hnt])
          · exact Or.inr hne

private theorem revealLabels_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (L : List Label) :
    ∀ (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState)
      (_hpend : ∀ g ∈ st.pending, PendingUnsampled st g)
      (_hd : ∀ ωRest, DetDom st (detSt (extendSecrets st ωRest)) (extendSecrets st ωRest))
      (kDet : FullSecrets mFts mWots → ProbComp Bool)
      (kBlind : BlindState mFts mWots → ProbComp Bool),
      (∀ st',
        (∀ sd, (st'.svMap sd).isSome ↔ (st.svMap sd).isSome ∨ .inl sd ∈ L) →
        (∀ s, (st'.nvMap s).isSome ↔ (st.nvMap s).isSome ∨ .inr s ∈ L) →
        st'.rLoMap = st.rLoMap → st'.ftsMap = st.ftsMap →
        st'.wotsTgtMap = st.wotsTgtMap → st'.wotsRawMap = st.wotsRawMap →
        st'.sd = st.sd → st'.sw = st.sw → st'.signedMsgs = st.signedMsgs →
        st'.log = st.log → st'.cache = st.cache →
        (∀ g ∈ st'.pending, PendingUnsampled st' g) →
        (∀ ωRest, DetDom st' (detSt (extendSecrets st' ωRest)) (extendSecrets st' ωRest)) →
        Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extendSecrets st' ωRest)] ≤
        Pr[= true | kBlind st']) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest => kDet (extendSecrets st ωRest)] ≤
      Pr[= true | revealLabels st L >>= kBlind] := by
  induction L with
  | nil =>
    intro st detSt hpend hd kDet kBlind hk
    simp only [revealLabels, pure_bind]
    exact hk st (fun _ => by simp) (fun _ => by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl hpend hd
  | cons u rest ih =>
    intro st detSt hpend hd kDet kBlind hk
    simp only [revealLabels, bind_assoc]
    apply revealLabel_step hD st detSt u hpend hd kDet (fun st1 => revealLabels st1 rest >>= kBlind)
    intro st1 hsv1 hnv1 hr1 hfts1 htgt1 hraw1 hsd1 hsw1 hsm1 hlog1 hc1 hpend1 hd1
    apply ih st1 detSt hpend1 hd1 kDet kBlind
    intro st2 hsv2 hnv2 hr2 hfts2 htgt2 hraw2 hsd2 hsw2 hsm2 hlog2 hc2 hpend2 hd2
    refine hk st2 (fun sd => ?_) (fun s => ?_)
      (hr2.trans hr1) (hfts2.trans hfts1) (htgt2.trans htgt1) (hraw2.trans hraw1)
      (hsd2.trans hsd1) (hsw2.trans hsw1) (hsm2.trans hsm1) (hlog2.trans hlog1) (hc2.trans hc1)
      hpend2 hd2
    · rw [hsv2, hsv1, List.mem_cons, or_assoc]
      exact or_congr_right (or_congr_left eq_comm)
    · rw [hnv2, hnv1, List.mem_cons, or_assoc]
      exact or_congr_right (or_congr_left eq_comm)

private theorem blindSignFromRaw_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState)
    (msg : Message) (rawFts : Fin mFts → BitVec 256)
    (hfts : st.ftsMap msg = some rawFts)
    (hi : BlindInv st) (hd : ∀ ωRest, DetDom st (detSt (extendSecrets st ωRest)) (extendSecrets st ωRest))
    (kDet : FullSecrets mFts mWots → Option (Bytes S_BYTES) → DetState → QueryCache HashSpec → ProbComp Bool)
    (kBlind : BlindState mFts mWots → Option (Bytes S_BYTES) → ProbComp Bool)
    (hk : ∀ st' (detSt' : FullSecrets mFts mWots → DetState) osig, BlindInv st' →
      (∀ ωRest, DetDom st' (detSt' (extendSecrets st' ωRest)) (extendSecrets st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
        kDet (extendSecrets st' ωRest) osig (detSt' (extendSecrets st' ωRest)) st'.cache] ≤
      Pr[= true | kBlind st' osig]) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
      let ω := extendSecrets st ωRest
      let p := signStepDet ω (detSt ω) msg
      kDet ω p.1 p.2 st.cache] ≤
    Pr[= true | blindSignFromRaw st msg rawFts >>= fun r => kBlind r.2 r.1] := by
  unfold blindSignFromRaw
  generalize hF : firstSome decodeHMsg mFts rawFts = oFts
  rcases oFts with _ | ⟨ctrFts, gd⟩
  · simp only [pure_bind]
    set st' : BlindState mFts mWots := { st with log := st.log ++ [⟨msg, none⟩] }
    have hi' : BlindInv st' := ⟨hi.hcons, hi.hsv, hi.hnv, hi.hrLo, hi.hftsSigned, hi.hwotsSigned, hi.hwotsRawPatch, hi.hpending⟩
    have hd' : ∀ ωR, DetDom st' (signStepDet (extendSecrets st' ωR) (detSt (extendSecrets st' ωR)) msg).2 (extendSecrets st' ωR) := by
      intro ωR
      have hd0 := hd ωR
      have hfEq : firstSome decodeHMsg mFts ((extendSecrets st' ωR).ftsRaw msg) = none := by
        simpa [st', extendSecrets, hfts] using hF
      unfold signStepDet; rw [hfEq]
      refine ⟨hd0.hsd, hd0.hsw, hd0.hsm, ?_, hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
      change (detSt (extendSecrets st ωR)).log ++ [⟨msg, none⟩] = st.log ++ [⟨msg, none⟩]
      rw [hd0.hlog]
    have hrew : ∀ ωR,
        (let ω := extendSecrets st ωR; let p := signStepDet ω (detSt ω) msg; kDet ω p.1 p.2 st.cache) =
        kDet (extendSecrets st' ωR) none (signStepDet (extendSecrets st' ωR) (detSt (extendSecrets st' ωR)) msg).2 st'.cache := by
      intro ωR
      have hfEq : firstSome decodeHMsg mFts ((extendSecrets st ωR).ftsRaw msg) = none := by
        simpa [extendSecrets, hfts] using hF
      have hp1 : (signStepDet (extendSecrets st ωR) (detSt (extendSecrets st ωR)) msg).1 = none := by
        unfold signStepDet; rw [hfEq]
      dsimp only; rw [hp1]; rfl
    simp_rw [hrew]
    exact hk st' (fun ω => (signStepDet ω (detSt ω) msg).2) none hi' hd'
  · dsimp only
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    simp only [bind_assoc]
    apply ensureWotsRaw_step hD st detSt (wotsLeafOfPos ⟨0, by decide⟩ pos) hi hd
      (fun ω => kDet ω (signStepDet ω (detSt ω) msg).1 (signStepDet ω (detSt ω) msg).2 st.cache) _
    intro st0 r0 hi0 hr0 hfts0 hsd0 hsw0 hsm0 hlog0 hc0 hrm0 hd0
    apply ensureWotsRaw_step hD st0 detSt (wotsLeafOfPos ⟨1, by decide⟩ pos) hi0 hd0
      (fun ω => kDet ω (signStepDet ω (detSt ω) msg).1 (signStepDet ω (detSt ω) msg).2 st.cache) _
    intro st1 r1 hi1 hr1 hfts1 hsd1 hsw1 hsm1 hlog1 hc1 hrm1 hd1
    apply ensureWotsRaw_step hD st1 detSt (wotsLeafOfPos ⟨2, by decide⟩ pos) hi1 hd1
      (fun ω => kDet ω (signStepDet ω (detSt ω) msg).1 (signStepDet ω (detSt ω) msg).2 st.cache) _
    intro st2 r2 hi2 hr2 hfts2 hsd2 hsw2 hsm2 hlog2 hc2 hrm2 hd2
    apply ensureWotsRaw_step hD st2 detSt (wotsLeafOfPos ⟨3, by decide⟩ pos) hi2 hd2
      (fun ω => kDet ω (signStepDet ω (detSt ω) msg).1 (signStepDet ω (detSt ω) msg).2 st.cache) _
    intro st3 r3 hi3 hr3 hfts3 hsd3 hsw3 hsm3 hlog3 hc3 hrm3 hd3
    have hfts3m : st3.ftsMap msg = some rawFts := by rw [hfts3, hfts2, hfts1, hfts0, hfts]
    have hc3Eq : st3.cache = st.cache := by rw [hc3, hc2, hc1, hc0]
    have hr0_3 : st3.wotsRawMap (wotsLeafOfPos ⟨0, by decide⟩ pos) = some r0 :=
      hrm3 _ _ (hrm2 _ _ (hrm1 _ _ hr0))
    have hr1_3 : st3.wotsRawMap (wotsLeafOfPos ⟨1, by decide⟩ pos) = some r1 :=
      hrm3 _ _ (hrm2 _ _ hr1)
    have hr2_3 : st3.wotsRawMap (wotsLeafOfPos ⟨2, by decide⟩ pos) = some r2 :=
      hrm3 _ _ hr2
    have hfail : ∀ (hnone : (match
          firstSome (decodeWots 0) (htSearchCap mWots 0) (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0),
          firstSome (decodeWots 1) (htSearchCap mWots 1) (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1),
          firstSome (decodeWots 2) (htSearchCap mWots 2) (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2),
          firstSome (decodeWots 3) (htSearchCap mWots 3) (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) with
        | some _, some _, some _, some _ => false | _, _, _, _ => true) = true),
        Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωR =>
          let ω := extendSecrets st3 ωR
          kDet ω (signStepDet ω (detSt ω) msg).1 (signStepDet ω (detSt ω) msg).2 st.cache] ≤
        Pr[= true | kBlind { st3 with log := st3.log ++ [⟨msg, none⟩] } none] := by
      intro hnone
      set st' : BlindState mFts mWots := { st3 with log := st3.log ++ [⟨msg, none⟩] }
      have hi' : BlindInv st' := ⟨hi3.hcons, hi3.hsv, hi3.hnv, hi3.hrLo, hi3.hftsSigned, hi3.hwotsSigned, hi3.hwotsRawPatch, hi3.hpending⟩
      have hssNone : ∀ ωR,
          let d := detSt (extendSecrets st3 ωR)
          signStepDet (extendSecrets st3 ωR) d msg = (none, { d with log := d.log ++ [⟨msg, none⟩] }) := by
        intro ωR
        have hfEq : firstSome decodeHMsg mFts ((extendSecrets st3 ωR).ftsRaw msg) = some (ctrFts, gd) := by
          simpa [extendSecrets, hfts3m] using hF
        have h0Eq : (extendSecrets st3 ωR).wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos) = r0 := by unfold extendSecrets; dsimp only; rw [hr0_3]
        have h1Eq : (extendSecrets st3 ωR).wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos) = r1 := by unfold extendSecrets; dsimp only; rw [hr1_3]
        have h2Eq : (extendSecrets st3 ωR).wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos) = r2 := by unfold extendSecrets; dsimp only; rw [hr2_3]
        have h3Eq : (extendSecrets st3 ωR).wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) = r3 := by unfold extendSecrets; dsimp only; rw [hr3]
        dsimp only
        unfold signStepDet; rw [hfEq]; dsimp only
        rw [h0Eq, h1Eq, h2Eq, h3Eq]
        generalize firstSome (decodeWots 0) (htSearchCap mWots 0) (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0) = o0 at hnone ⊢
        generalize firstSome (decodeWots 1) (htSearchCap mWots 1) (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1) = o1 at hnone ⊢
        generalize firstSome (decodeWots 2) (htSearchCap mWots 2) (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2) = o2 at hnone ⊢
        generalize firstSome (decodeWots 3) (htSearchCap mWots 3) (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) = o3 at hnone ⊢
        rcases o0 with _ | ⟨_, _⟩; · rfl
        rcases o1 with _ | ⟨_, _⟩; · rfl
        rcases o2 with _ | ⟨_, _⟩; · rfl
        rcases o3 with _ | ⟨_, _⟩; · rfl
        cases hnone
      have hd' : ∀ ωR, DetDom st' (signStepDet (extendSecrets st' ωR) (detSt (extendSecrets st' ωR)) msg).2 (extendSecrets st' ωR) := by
        intro ωR
        have hd0 := hd3 ωR
        change DetDom st' (signStepDet (extendSecrets st3 ωR) (detSt (extendSecrets st3 ωR)) msg).2 (extendSecrets st3 ωR)
        rw [hssNone ωR]
        exact ⟨hd0.hsd, hd0.hsw, hd0.hsm, by simp [st', hd0.hlog], hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
      have hrew : ∀ ωR,
          kDet (extendSecrets st3 ωR)
            (signStepDet (extendSecrets st3 ωR) (detSt (extendSecrets st3 ωR)) msg).1
            (signStepDet (extendSecrets st3 ωR) (detSt (extendSecrets st3 ωR)) msg).2 st.cache =
          kDet (extendSecrets st' ωR) none (signStepDet (extendSecrets st' ωR) (detSt (extendSecrets st' ωR)) msg).2 st'.cache := by
        intro ωR
        have hExt' : extendSecrets st' ωR = extendSecrets st3 ωR := rfl
        have hc' : st'.cache = st.cache := hc3Eq
        rw [hExt', hc', hssNone ωR]
      simp_rw [hrew]
      exact hk st' (fun ω => (signStepDet ω (detSt ω) msg).2) none hi' hd'
    generalize hw0 : firstSome (decodeWots 0) (htSearchCap mWots 0) (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0) = o0 at hfail ⊢
    generalize hw1 : firstSome (decodeWots 1) (htSearchCap mWots 1) (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1) = o1 at hfail ⊢
    generalize hw2 : firstSome (decodeWots 2) (htSearchCap mWots 2) (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2) = o2 at hfail ⊢
    generalize hw3 : firstSome (decodeWots 3) (htSearchCap mWots 3) (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) = o3 at hfail ⊢
    rcases o0 with _ | ⟨c0, cw0⟩; · simp only [pure_bind]; exact hfail rfl
    rcases o1 with _ | ⟨c1, cw1⟩; · simp only [pure_bind]; exact hfail rfl
    rcases o2 with _ | ⟨c2, cw2⟩; · simp only [pure_bind]; exact hfail rfl
    rcases o3 with _ | ⟨c3, cw3⟩; · simp only [pure_bind]; exact hfail rfl
    dsimp only
    let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
    let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
    simp only [bind_assoc, pure_bind]
    apply revealRLo_step hD st3 detSt msg hi3.hpending hd3
      (fun ω => kDet ω (signStepDet ω (detSt ω) msg).1 (signStepDet ω (detSt ω) msg).2 st.cache) _
    intro st5 r hr5 hr5Dom hsv5 hnv5 hfts5 htgt5 hraw5 hsd5 hsw5 hsm5 hlog5 hc5 hpend5 hd5
    apply revealLabels_step hD (sigDisclosedLabels gd cws) st5 detSt hpend5 hd5
      (fun ω => kDet ω (signStepDet ω (detSt ω) msg).1 (signStepDet ω (detSt ω) msg).2 st.cache) _
    intro st6 hsv6 hnv6 hr6 hfts6 htgt6 hraw6 hsd6 hsw6 hsm6 hlog6 hc6 hpend6 hd6
    let sig := encodeSig
      { r := r
        nodes := canonicalSigNodes (partialCircuitVals st6) gd cws
        ctrFts := BitVec.ofNat 26 ctrFts
        ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) }
    set st7 : BlindState mFts mWots :=
      { st6 with
        sd := gd :: st6.sd
        sw := updateSw4 st6.sw pos ctrs cws
        signedMsgs := msg :: st6.signedMsgs
        log := st6.log ++ [⟨msg, some sig⟩] }
    have hRaw4 : ∀ l : Fin D_LAYERS, ∃ rawL, st6.wotsRawMap (wotsLeafOfPos l pos) = some rawL ∧
        firstSome (decodeWots l.val) (htSearchCap mWots l.val)
          (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) rawL) = some (ctrs l, cws l) := by
      intro l; rw [hraw6, hraw5]
      fin_cases l
      · exact ⟨r0, hr0_3, hw0⟩
      · exact ⟨r1, hr1_3, hw1⟩
      · exact ⟨r2, hr2_3, hw2⟩
      · exact ⟨r3, hr3, hw3⟩
    have hagree : ∀ l : Fin D_LAYERS, ∀ p, st6.sw (wotsLeafOfPos l pos) = some p → p = (ctrs l, cws l) := by
      intro l p hp
      rw [hsw6, hsw5] at hp
      obtain ⟨rawL, _, hrawL, _, hfsL, _⟩ := hi3.hwotsSigned _ p.1 p.2 hp
      obtain ⟨rawL', hrawL', hfsL'⟩ := hRaw4 l
      rw [hraw6, hraw5, hrawL] at hrawL'; injection hrawL' with hreq; subst hreq
      change firstSome (decodeWots l.val) (htSearchCap mWots l.val)
        (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) rawL) = some (p.1, p.2) at hfsL
      rw [hfsL] at hfsL'
      exact Option.some.inj hfsL'
    have hval : ∀ l : Fin D_LAYERS, wotsValid l.val (cws l) := by
      intro l
      obtain ⟨rawL, _, hfsL⟩ := hRaw4 l
      obtain ⟨_, hdec, _, _⟩ := firstSome_some_spec (decodeWots l.val) (htSearchCap mWots l.val) _ (ctrs l) (cws l) hfsL
      exact ((decodeWots_some_iff l.val _ _).mp hdec).2
    have hi7 : BlindInv st7 := by
      refine ⟨signedConsistent_updateSw4 (hsw6 ▸ hsw5 ▸ hsd6 ▸ hsd5 ▸ hi3.hcons) gd ctrs cws hagree hval,
        ?_, ?_, ?_, ?_, ?_, ?_, hpend6⟩
      · intro sd'
        rw [disclosed_updateSw4_iff gd ctrs cws hagree (.inl sd')]
        have h1 := hsv6 sd'; rw [hsv5, hi3.hsv, ← hsd5, ← hsw5, ← hsd6, ← hsw6] at h1
        exact h1
      · intro s'
        rw [disclosed_updateSw4_iff gd ctrs cws hagree (.inr s')]
        have h1 := hnv6 s'; rw [hnv5, hi3.hnv, ← hsd5, ← hsw5, ← hsd6, ← hsw6] at h1
        exact h1
      · intro m'
        change (st6.rLoMap m').isSome = true ↔ m' ∈ msg :: st6.signedMsgs
        rw [hr6, hr5Dom, hi3.hrLo, hsm6, hsm5, List.mem_cons, or_comm]
      · intro m' hm'
        change (st6.ftsMap m').isSome = true
        rw [hfts6, hfts5]
        rcases List.mem_cons.mp hm' with rfl | hrest
        · rw [hfts3m]; rfl
        · rw [hsm6, hsm5] at hrest; exact hi3.hftsSigned m' hrest
      · intro w ctr' cw' hw'
        change updateSw4 st6.sw pos ctrs cws w = some (ctr', cw') at hw'
        by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
        · rcases hex with ⟨l, rfl⟩
          rw [updateSw4_apply_layer] at hw'
          injection hw' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          obtain ⟨rawL, hrawL, hfsL⟩ := hRaw4 l
          have hraw3 : st3.wotsRawMap (wotsLeafOfPos l pos) = some rawL := by rwa [hraw6, hraw5] at hrawL
          obtain ⟨tgtL, htgtL, hcwL⟩ := hi3.hwotsRawPatch _ rawL hraw3
          exact ⟨rawL, tgtL, hrawL, by rw [htgt6, htgt5]; exact htgtL, hfsL, hcwL _ _ hfsL⟩
        · push Not at hex
          rw [updateSw4_apply_of_ne _ _ _ _ hex, hsw6, hsw5] at hw'
          obtain ⟨rawL, tgtL, hrawL, htgtL, hfsL, hcwL⟩ := hi3.hwotsSigned w ctr' cw' hw'
          exact ⟨rawL, tgtL, by rw [hraw6, hraw5]; exact hrawL, by rw [htgt6, htgt5]; exact htgtL, hfsL, hcwL⟩
      · intro w raw' hraw'
        change st6.wotsRawMap w = some raw' at hraw'
        rw [hraw6, hraw5] at hraw'
        obtain ⟨tgtL, htgtL, hcwL⟩ := hi3.hwotsRawPatch w raw' hraw'
        exact ⟨tgtL, by rw [htgt6, htgt5]; exact htgtL, hcwL⟩
    have hsigEq : ∀ ωR,
        encodeSig
          { r := (extendSecrets st6 ωR).rLo msg
            nodes := canonicalSigNodes (extendSecrets st6 ωR).v gd cws
            ctrFts := BitVec.ofNat 26 ctrFts
            ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) } = sig := by
      intro ωR
      have hrEq : (extendSecrets st6 ωR).rLo msg = r := by simp [extendSecrets, hr6, hr5]
      have hnodesEq : canonicalSigNodes (extendSecrets st6 ωR).v gd cws =
          canonicalSigNodes (partialCircuitVals st6) gd cws := by
        apply canonicalSigNodes_congr; intro u hu
        cases u with
        | inl sd' =>
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hsv6 sd').mpr (Or.inr hu))
          simp [labelNode, partialCircuitVals, extendSecrets, hx]
        | inr s' =>
          obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp ((hnv6 s').mpr (Or.inr hu))
          simp [labelNode, siteVal, partialCircuitVals, extendSecrets, hnd]
      simp only [sig, hrEq, hnodesEq]
    have hssSome : ∀ ωR,
        let d := detSt (extendSecrets st6 ωR)
        signStepDet (extendSecrets st6 ωR) d msg =
          (some sig,
            { d with
              sd := gd :: d.sd
              sw := updateSw4 d.sw pos ctrs cws
              signedMsgs := msg :: d.signedMsgs
              log := d.log ++ [⟨msg, some sig⟩] }) := by
      intro ωR
      have hfEq : firstSome decodeHMsg mFts ((extendSecrets st6 ωR).ftsRaw msg) = some (ctrFts, gd) := by
        simpa [extendSecrets, hfts6, hfts5, hfts3m] using hF
      have h0Eq : (extendSecrets st6 ωR).wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos) = r0 := by unfold extendSecrets; dsimp only; rw [hraw6, hraw5, hr0_3]
      have h1Eq : (extendSecrets st6 ωR).wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos) = r1 := by unfold extendSecrets; dsimp only; rw [hraw6, hraw5, hr1_3]
      have h2Eq : (extendSecrets st6 ωR).wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos) = r2 := by unfold extendSecrets; dsimp only; rw [hraw6, hraw5, hr2_3]
      have h3Eq : (extendSecrets st6 ωR).wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) = r3 := by unfold extendSecrets; dsimp only; rw [hraw6, hraw5, hr3]
      dsimp only
      unfold signStepDet; rw [hfEq]; dsimp only
      rw [h0Eq, h1Eq, h2Eq, h3Eq, hw0, hw1, hw2, hw3]; dsimp only
      change (some (encodeSig
        { r := (extendSecrets st6 ωR).rLo msg
          nodes := canonicalSigNodes (extendSecrets st6 ωR).v gd cws
          ctrFts := BitVec.ofNat 26 ctrFts
          ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) }), _) = _
      rw [hsigEq ωR]
    have hExt7 : ∀ ωR, extendSecrets st7 ωR = extendSecrets st6 ωR := fun _ => rfl
    have hd7 : ∀ ωR, DetDom st7 (signStepDet (extendSecrets st7 ωR) (detSt (extendSecrets st7 ωR)) msg).2 (extendSecrets st7 ωR) := by
      intro ωR; rw [hExt7 ωR, hssSome ωR]
      have hd0 := hd6 ωR
      exact ⟨by simp [st7, hd0.hsd], by simp [st7, hd0.hsw], by simp [st7, hd0.hsm],
        by simp [st7, hd0.hlog], hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
    have hc7 : st7.cache = st.cache := by change st6.cache = st.cache; rw [hc6, hc5, hc3Eq]
    have hrew : ∀ ωR,
        kDet (extendSecrets st6 ωR)
          (signStepDet (extendSecrets st6 ωR) (detSt (extendSecrets st6 ωR)) msg).1
          (signStepDet (extendSecrets st6 ωR) (detSt (extendSecrets st6 ωR)) msg).2 st.cache =
        kDet (extendSecrets st7 ωR) (some sig) (signStepDet (extendSecrets st7 ωR) (detSt (extendSecrets st7 ωR)) msg).2 st7.cache := by
      intro ωR; rw [hExt7 ωR, hc7, hssSome ωR]
    simp_rw [hrew]
    exact hk st7 (fun ω => (signStepDet ω (detSt ω) msg).2) (some sig) hi7 hd7

/-! #### 5c (cont.). Main Inductive Couplings (`blind_runHash_ge_detached`, `blind_interact_ge_detached`, `detached_le_blind`) -/

private theorem blind_runHash_ge_detached {α : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (p : OracleComp HashSpec α) :
    ∀ (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState)
      (_hi : BlindInv st) (_hd : ∀ ωRest, DetDom st (detSt (extendSecrets st ωRest)) (extendSecrets st ωRest))
      (kDet : FullSecrets mFts mWots → (α × DetState) × QueryCache HashSpec → ProbComp Bool)
      (kBlind : BlindState mFts mWots → α → ProbComp Bool),
      (∀ st' (detSt' : FullSecrets mFts mWots → DetState) a, BlindInv st' →
        (∀ ωRest, DetDom st' (detSt' (extendSecrets st' ωRest)) (extendSecrets st' ωRest)) →
        Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
          kDet (extendSecrets st' ωRest) ((a, detSt' (extendSecrets st' ωRest)), st'.cache)] ≤
        Pr[= true | kBlind st' a]) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
        (simulateQ shared (detachedRunHash (extendSecrets st ωRest) p (detSt (extendSecrets st ωRest)))).run st.cache >>=
          kDet (extendSecrets st ωRest)] ≤
      Pr[= true | blindRunHash p st >>= fun r => kBlind r.2 r.1] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro st detSt hi hd kDet kBlind hk
    rw [blindRunHash_pure, pure_bind]
    have hrew : ∀ ωR, (simulateQ shared (detachedRunHash (extendSecrets st ωR) (pure a) (detSt (extendSecrets st ωR)))).run st.cache >>=
        kDet (extendSecrets st ωR) = kDet (extendSecrets st ωR) ((a, detSt (extendSecrets st ωR)), st.cache) := by
      intro ωR; simp [detachedRunHash]
    simp_rw [hrew]
    exact hk st detSt a hi hd
  | query_bind q k ih =>
    intro st detSt hi hd kDet kBlind hk
    rw [blindRunHash_query, bind_assoc]
    have hrew : ∀ ωR,
        (simulateQ shared (detachedRunHash (extendSecrets st ωR)
            ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k)
            (detSt (extendSecrets st ωR)))).run st.cache >>= kDet (extendSecrets st ωR) =
        (simulateQ shared (detachedQuery (extendSecrets st ωR) (detSt (extendSecrets st ωR)) q)).run st.cache >>= fun r =>
          (simulateQ shared (detachedRunHash (extendSecrets st ωR) (k r.1.1) r.1.2)).run r.2 >>= kDet (extendSecrets st ωR) := by
      intro ωR
      have hdh : detachedRunHash (extendSecrets st ωR)
          ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k)
          (detSt (extendSecrets st ωR)) =
        detachedQuery (extendSecrets st ωR) (detSt (extendSecrets st ωR)) q >>= fun p =>
          detachedRunHash (extendSecrets st ωR) (k p.1) p.2 := by simp [detachedRunHash]
      rw [hdh, simulateQ_bind, StateT.run_bind, bind_assoc]
    simp_rw [hrew]
    apply blindQuery_step hD st detSt q hi hd
      (fun ω r => (simulateQ shared (detachedRunHash ω (k r.1.1) r.1.2)).run r.2 >>= kDet ω)
      (fun st1 ans => blindRunHash (k ans) st1 >>= fun r => kBlind r.2 r.1)
    intro st1 detSt1 ans hi1 hd1
    exact ih ans st1 detSt1 hi1 hd1 kDet kBlind hk

private theorem blind_interact_ge_detached {α : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ (rem srem restLen : Nat), srem ≤ restLen →
    ∀ (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState)
      (_hi : BlindInv st) (_hd : ∀ ωRest, DetDom st (detSt (extendSecrets st ωRest)) (extendSecrets st ωRest))
      (kDet : FullSecrets mFts mWots → ((Option (α × Nat) × DetState) × QueryCache HashSpec) → ProbComp Bool)
      (kBlind : BlindState mFts mWots → Option (α × Nat) → ProbComp Bool),
      (∀ st' t res, kBlind { st' with tapeRest := t } res = kBlind st' res) →
      (∀ st' (detSt' : FullSecrets mFts mWots → DetState) res, BlindInv st' →
        (∀ ωRest, DetDom st' (detSt' (extendSecrets st' ωRest)) (extendSecrets st' ωRest)) →
        Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
          kDet (extendSecrets st' ωRest) ((res, detSt' (extendSecrets st' ωRest)), st'.cache)] ≤
        Pr[= true | kBlind st' res]) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
        (simulateQ shared (detachedInteract (extendSecrets st ωRest) p rem srem (detSt (extendSecrets st ωRest)))).run st.cache >>=
          kDet (extendSecrets st ωRest)] ≤
      Pr[= true | BgsOccupancy.sampleTape restLen >>= fun tape =>
        blindInteract p rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem restLen _ st detSt hi hd kDet kBlind hkTape hk
    have hL : ∀ ωR, (simulateQ shared (detachedInteract (extendSecrets st ωR) (pure a) rem srem (detSt (extendSecrets st ωR)))).run st.cache >>=
        kDet (extendSecrets st ωR) = kDet (extendSecrets st ωR) ((some (a, rem), detSt (extendSecrets st ωR)), st.cache) := by
      intro ωR; rw [detachedInteract_pure]; simp
    have hR : ∀ tape, (blindInteract (pure a) rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
        kBlind st (some (a, rem)) := by
      intro tape; rw [blindInteract_pure, pure_bind, hkTape]
    simp_rw [hL, hR]
    have hR0 : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun _ => kBlind st (some (a, rem))] =
        Pr[= true | kBlind st (some (a, rem))] := by
      rw [← probOutput_evalSPMF, evalSPMF_bind_const_of_probFailure_zero (BgsOccupancy.sampleTape restLen) (by simp), probOutput_evalSPMF]
    rw [hR0]
    exact hk st detSt (some (a, rem)) hi hd
  | query_bind q k ih =>
    intro rem srem restLen hle st detSt hi hd kDet kBlind hkTape hk
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        have hL : ∀ ωR,
            (simulateQ shared (detachedInteract (extendSecrets st ωR)
                ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inl coin))) :
                  OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                rem srem (detSt (extendSecrets st ωR)))).run st.cache >>= kDet (extendSecrets st ωR) =
            query (spec := unifSpec) coin >>= fun x =>
              (simulateQ shared (detachedInteract (extendSecrets st ωR) (k x) rem srem (detSt (extendSecrets st ωR)))).run st.cache >>=
                kDet (extendSecrets st ωR) := by
          intro ωR
          rw [detachedInteract_query]; dsimp only
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
          change ((do let v ← query (spec := unifSpec) coin; pure (v, st.cache)) : ProbComp _) >>= _ = _
          simp only [bind_assoc, pure_bind]
        have hR : ∀ tape,
            (blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inl coin))) :
                  OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
            query (spec := unifSpec) coin >>= fun x =>
              blindInteract (k x) rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1 := by
          intro tape; rw [blindInteract_query]; dsimp only; simp only [bind_assoc]
        simp_rw [hL, hR]
        rw [← probOutput_evalSPMF, evalSPMF_bind_bind_swap (sampleFullSecrets mFts mWots D) (query (spec := unifSpec) coin), probOutput_evalSPMF]
        have hRswap : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun tape =>
            query (spec := unifSpec) coin >>= fun x =>
              blindInteract (k x) rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] =
            Pr[= true | query (spec := unifSpec) coin >>= fun x =>
              BgsOccupancy.sampleTape restLen >>= fun tape =>
                blindInteract (k x) rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] := by
          rw [← probOutput_evalSPMF, evalSPMF_bind_bind_swap (BgsOccupancy.sampleTape restLen) (query (spec := unifSpec) coin), probOutput_evalSPMF]
        rw [hRswap, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (ih x rem srem restLen hle st detSt hi hd kDet kBlind hkTape hk)
      | inr hq =>
        by_cases h0 : rem = 0
        · have hL : ∀ ωR,
              (simulateQ shared (detachedInteract (extendSecrets st ωR)
                  ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq))) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem (detSt (extendSecrets st ωR)))).run st.cache >>= kDet (extendSecrets st ωR) =
              kDet (extendSecrets st ωR) ((none, detSt (extendSecrets st ωR)), st.cache) := by
            intro ωR; rw [detachedInteract_query]; dsimp only; rw [if_pos h0]; simp
          have hR : ∀ tape,
              (blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq))) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
              kBlind st none := by
            intro tape; rw [blindInteract_query]; dsimp only; rw [if_pos h0, pure_bind, hkTape]
          simp_rw [hL, hR]
          have hR0 : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun _ => kBlind st none] =
              Pr[= true | kBlind st none] := by
            rw [← probOutput_evalSPMF, evalSPMF_bind_const_of_probFailure_zero (BgsOccupancy.sampleTape restLen) (by simp), probOutput_evalSPMF]
          rw [hR0]
          exact hk st detSt none hi hd
        · have hL : ∀ ωR,
              (simulateQ shared (detachedInteract (extendSecrets st ωR)
                  ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq))) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem (detSt (extendSecrets st ωR)))).run st.cache >>= kDet (extendSecrets st ωR) =
              (simulateQ shared (detachedQuery (extendSecrets st ωR) (detSt (extendSecrets st ωR)) hq)).run st.cache >>= fun r =>
                (simulateQ shared (detachedInteract (extendSecrets st ωR) (k r.1.1) (rem - 1) srem r.1.2)).run r.2 >>=
                  kDet (extendSecrets st ωR) := by
            intro ωR; rw [detachedInteract_query]; dsimp only; rw [if_neg h0, simulateQ_bind, StateT.run_bind, bind_assoc]
          have hR : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun tape =>
              blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq))) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] =
              Pr[= true | blindQuery st hq >>= fun p =>
                BgsOccupancy.sampleTape restLen >>= fun tape =>
                  blindInteract (k p.1) (rem - 1) srem { p.2 with tapeRest := tape } >>= fun r => kBlind r.2 r.1] := by
            have hstep : ∀ tape,
                (blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq))) :
                      OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                    rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
                blindQuery st hq >>= fun p =>
                  blindInteract (k p.1) (rem - 1) srem { p.2 with tapeRest := tape } >>= fun r => kBlind r.2 r.1 := by
              intro tape
              rw [blindInteract_query]; dsimp only; rw [if_neg h0, map_blindQuery_tapeRest]
              simp only [map_eq_pure_bind, bind_assoc, pure_bind]
            simp_rw [hstep]
            rw [← probOutput_evalSPMF, evalSPMF_bind_bind_swap (BgsOccupancy.sampleTape restLen) (blindQuery st hq), probOutput_evalSPMF]
          simp_rw [hL]
          rw [hR]
          apply blindQuery_step hD st detSt hq hi hd
            (fun ω r => (simulateQ shared (detachedInteract ω (k r.1.1) (rem - 1) srem r.1.2)).run r.2 >>= kDet ω)
            (fun st1 ans => BgsOccupancy.sampleTape restLen >>= fun tape =>
              blindInteract (k ans) (rem - 1) srem { st1 with tapeRest := tape } >>= fun r => kBlind r.2 r.1)
          intro st1 detSt1 ans hi1 hd1
          exact ih ans (rem - 1) srem restLen hle st1 detSt1 hi1 hd1 kDet kBlind hkTape hk
    | inr msg =>
      by_cases h0 : rem = 0 ∨ srem = 0
      · have hL : ∀ ωR,
            (simulateQ shared (detachedInteract (extendSecrets st ωR)
                ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                  OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                rem srem (detSt (extendSecrets st ωR)))).run st.cache >>= kDet (extendSecrets st ωR) =
            kDet (extendSecrets st ωR) ((none, detSt (extendSecrets st ωR)), st.cache) := by
          intro ωR; rw [detachedInteract_query]; dsimp only; rw [if_pos h0]; simp
        have hR : ∀ tape,
            (blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                  OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
            kBlind st none := by
          intro tape; rw [blindInteract_query]; dsimp only; rw [if_pos h0, pure_bind, hkTape]
        simp_rw [hL, hR]
        have hR0 : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun _ => kBlind st none] =
            Pr[= true | kBlind st none] := by
          rw [← probOutput_evalSPMF, evalSPMF_bind_const_of_probFailure_zero (BgsOccupancy.sampleTape restLen) (by simp), probOutput_evalSPMF]
        rw [hR0]
        exact hk st detSt none hi hd
      · have hL : ∀ ωR,
            (simulateQ shared (detachedInteract (extendSecrets st ωR)
                ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                  OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                rem srem (detSt (extendSecrets st ωR)))).run st.cache >>= kDet (extendSecrets st ωR) =
            (let ω := extendSecrets st ωR
             let p := signStepDet ω (detSt ω) msg
             (simulateQ shared (detachedInteract ω (k p.1) (rem - 1) (srem - 1) p.2)).run st.cache >>= kDet ω) := by
          intro ωR; rw [detachedInteract_query]; dsimp only; rw [if_neg h0]
        simp_rw [hL]
        have hsPos : 1 ≤ srem := by omega
        have hrPos : 1 ≤ restLen := le_trans hsPos hle
        cases hfts : st.ftsMap msg with
        | some rawFts =>
          have hR : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun tape =>
              blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] =
              Pr[= true | blindSignFromRaw st msg rawFts >>= fun p =>
                BgsOccupancy.sampleTape restLen >>= fun tape =>
                  blindInteract (k p.1) (rem - 1) (srem - 1) { p.2 with tapeRest := tape } >>= fun r => kBlind r.2 r.1] := by
            have hstep : ∀ tape,
                (blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                      OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                    rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
                blindSignFromRaw st msg rawFts >>= fun p =>
                  blindInteract (k p.1) (rem - 1) (srem - 1) { p.2 with tapeRest := tape } >>= fun r => kBlind r.2 r.1 := by
              intro tape
              rw [blindInteract_query]; dsimp only; rw [if_neg h0]
              unfold blindSignStep blindEnsureFts; dsimp only; rw [hfts, pure_bind, map_blindSignFromRaw_tapeRest]
              simp only [map_eq_pure_bind, bind_assoc, pure_bind]
            simp_rw [hstep]
            rw [← probOutput_evalSPMF, evalSPMF_bind_bind_swap (BgsOccupancy.sampleTape restLen) (blindSignFromRaw st msg rawFts), probOutput_evalSPMF]
          rw [hR]
          apply blindSignFromRaw_step hD st detSt msg rawFts hfts hi hd
            (fun ω osig detSt' c => (simulateQ shared (detachedInteract ω (k osig) (rem - 1) (srem - 1) detSt')).run c >>= kDet ω)
            (fun st1 osig => BgsOccupancy.sampleTape restLen >>= fun tape =>
              blindInteract (k osig) (rem - 1) (srem - 1) { st1 with tapeRest := tape } >>= fun r => kBlind r.2 r.1)
          intro st1 detSt1 osig hi1 hd1
          exact ih osig (rem - 1) (srem - 1) restLen (by omega) st1 detSt1 hi1 hd1 kDet kBlind hkTape hk
        | none =>
          obtain ⟨m', hm'⟩ : ∃ m', restLen = m' + 1 := ⟨restLen - 1, by omega⟩
          subst hm'
          have hR : Pr[= true | BgsOccupancy.sampleTape (m' + 1) >>= fun tape =>
              blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] =
              Pr[= true | BgsOccupancy.sampleGoodDigest >>= fun gd =>
                sampleVec mFts >>= fun raw0 =>
                let raw := patchAt decodeHMsg reencodeHMsg mFts raw0 gd
                let st1 : BlindState mFts mWots := { st with ftsMap := Function.update st.ftsMap msg (some raw) }
                blindSignFromRaw st1 msg raw >>= fun p =>
                  BgsOccupancy.sampleTape m' >>= fun rest =>
                    blindInteract (k p.1) (rem - 1) (srem - 1) { p.2 with tapeRest := rest } >>= fun r => kBlind r.2 r.1] := by
            have hS :
                𝒮[BgsOccupancy.sampleTape (m' + 1) >>= fun tape =>
                    blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                          OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                        rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] =
                𝒮[BgsOccupancy.sampleGoodDigest >>= fun gd =>
                    sampleVec mFts >>= fun raw0 =>
                    let raw := patchAt decodeHMsg reencodeHMsg mFts raw0 gd
                    let st1 : BlindState mFts mWots := { st with ftsMap := Function.update st.ftsMap msg (some raw) }
                    blindSignFromRaw st1 msg raw >>= fun p =>
                      BgsOccupancy.sampleTape m' >>= fun rest =>
                        blindInteract (k p.1) (rem - 1) (srem - 1) { p.2 with tapeRest := rest } >>= fun r => kBlind r.2 r.1] := by
              conv_lhs => unfold BgsOccupancy.sampleTape
              simp only [bind_assoc, pure_bind]
              apply evalSPMF_bind_congr' _; intro gd
              have hstep : ∀ rest,
                  (blindInteract ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                        OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                      rem srem { st with tapeRest := gd :: rest } >>= fun r => kBlind r.2 r.1) =
                  (sampleVec mFts >>= fun raw0 =>
                    let raw := patchAt decodeHMsg reencodeHMsg mFts raw0 gd
                    let st1 : BlindState mFts mWots := { st with ftsMap := Function.update st.ftsMap msg (some raw) }
                    blindSignFromRaw st1 msg raw) >>= fun p =>
                      blindInteract (k p.1) (rem - 1) (srem - 1) { p.2 with tapeRest := rest } >>= fun r => kBlind r.2 r.1 := by
                intro rest
                rw [blindInteract_query]; dsimp only; rw [if_neg h0]
                unfold blindSignStep blindEnsureFts; dsimp only; rw [hfts]; dsimp only
                simp only [bind_assoc, pure_bind]
                apply congrArg (Bind.bind _); funext raw0
                have hbs := map_blindSignFromRaw_tapeRest
                  { st with ftsMap := Function.update st.ftsMap msg (some (patchAt decodeHMsg reencodeHMsg mFts raw0 gd)) }
                  msg (patchAt decodeHMsg reencodeHMsg mFts raw0 gd) rest
                refine (congrArg (fun m => m >>= fun p => blindInteract (k p.1) (rem - 1) (srem - 1) p.2 >>= fun r => kBlind r.2 r.1) hbs).trans ?_
                rw [map_eq_pure_bind, bind_assoc]
                apply congrArg (Bind.bind _); funext p; rw [pure_bind]
              simp_rw [hstep]
              exact (evalSPMF_bind_bind_swap (BgsOccupancy.sampleTape m')
                (sampleVec mFts >>= fun raw0 =>
                  let raw := patchAt decodeHMsg reencodeHMsg mFts raw0 gd
                  let st1 : BlindState mFts mWots := { st with ftsMap := Function.update st.ftsMap msg (some raw) }
                  blindSignFromRaw st1 msg raw) _).trans (by simp only [bind_assoc])
            rw [← probOutput_evalSPMF, hS, probOutput_evalSPMF]
          rw [hR]
          rw [← probOutput_evalSPMF, ← absorb_fts_patch hD st msg hfts
            (fun ω => let p := signStepDet ω (detSt ω) msg;
              (simulateQ shared (detachedInteract ω (k p.1) (rem - 1) (srem - 1) p.2)).run st.cache >>= kDet ω), probOutput_evalSPMF]
          rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          apply ENNReal.tsum_le_tsum; intro gd
          apply mul_le_mul' (le_rfl : _ ≤ (_ : ENNReal))
          rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          apply ENNReal.tsum_le_tsum; intro raw0
          apply mul_le_mul' (le_rfl : _ ≤ (_ : ENNReal))
          set raw := patchAt decodeHMsg reencodeHMsg mFts raw0 gd
          set st1 : BlindState mFts mWots := { st with ftsMap := Function.update st.ftsMap msg (some raw) }
          have hi1 : BlindInv st1 := by
            refine ⟨hi.hcons, hi.hsv, hi.hnv, hi.hrLo, fun m hm => ?_, hi.hwotsSigned, hi.hwotsRawPatch, hi.hpending⟩
            by_cases he : m = msg
            · subst he; simp [st1]
            · simp [st1, Function.update_of_ne he, hi.hftsSigned m hm]
          have hd1 : ∀ ωR, DetDom st1 (detSt (extendSecrets st1 ωR)) (extendSecrets st1 ωR) := by
            intro ωR
            have hExt := extendSecrets_fts_update_of_none st msg hfts raw ωR
            have hd0 := hd { ωR with ftsRaw := Function.update ωR.ftsRaw msg raw }
            rw [← hExt] at hd0
            exact ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
          apply blindSignFromRaw_step hD st1 detSt msg raw (by simp [st1]) hi1 hd1
            (fun ω osig detSt' c => (simulateQ shared (detachedInteract ω (k osig) (rem - 1) (srem - 1) detSt')).run c >>= kDet ω)
            (fun st2 osig => BgsOccupancy.sampleTape m' >>= fun rest =>
              blindInteract (k osig) (rem - 1) (srem - 1) { st2 with tapeRest := rest } >>= fun r => kBlind r.2 r.1)
          intro st2 detSt2 osig hi2 hd2
          exact ih osig (rem - 1) (srem - 1) m' (by omega) st2 detSt2 hi2 hd2 kDet kBlind hkTape hk

/-- Step 5c: The detached game's winning probability is bounded by the online blind simulator
    run on an independent digest tape `tape ← sampleTape (min Q LIFETIME)` followed by realizing
    unsampled secrets `ωRest ← sampleFullSecrets`. -/
theorem detached_le_blind {mFts mWots : Nat} (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[= true | sampleFullSecrets mFts mWots (allDomain Q adv) >>= fun ω =>
      (simulateQ shared (detachedGame ω Q adv)).run' ∅] ≤
    Pr[= true | BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
      runBlindGame mFts mWots Q adv tape >>= fun st =>
      sampleFullSecrets mFts mWots (allDomain Q adv) >>= fun ωRest =>
        pure (blindBad st (extendSecrets st ωRest))] := by
  let D := allDomain Q adv
  have hD : FullDomain D := fullDomain_allDomain Q adv
  let stEmpty : BlindState mFts mWots :=
    { svMap := fun _ => none, nvMap := fun _ => none, nhMap := fun _ => none,
      rLoMap := fun _ => none, ftsMap := fun _ => none, wotsTgtMap := fun _ => none,
      wotsRawMap := fun _ => none, sd := [], sw := fun _ => none, signedMsgs := [],
      log := [], cache := ∅, tapeRest := [], badNonTag3 := false, pending := [], tag3Ans := [] }
  have hExtEmpty : ∀ ω : FullSecrets mFts mWots, extendSecrets stEmpty ω = ω := by
    intro ω; cases ω with
    | mk sk v rLo rHi ftsRaw wotsRaw => cases v; rfl
  have hLHS :
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] =
      Pr[= true | ($ᵗ Node : ProbComp Node) >>= fun topNd =>
        sampleFullSecrets mFts mWots D >>= fun ωRest =>
          (simulateQ shared (detachedGame (extendSecrets (initBlindState topNd []) ωRest) Q adv)).run' ∅] := by
    have hinitEq : ∀ topNd : Node,
        initBlindState (mFts := mFts) (mWots := mWots) topNd [] =
          { stEmpty with nvMap := Function.update stEmpty.nvMap topRootSite (some topNd) } := by
      intro topNd
      unfold initBlindState; dsimp only [stEmpty]; congr 1
      funext s; by_cases h : s = topRootSite
      · subst h; simp
      · simp [h]
    have hS :
        𝒮[sampleFullSecrets mFts mWots D >>= fun ω =>
            (simulateQ shared (detachedGame ω Q adv)).run' ∅] =
        𝒮[($ᵗ Node : ProbComp Node) >>= fun topNd =>
            sampleFullSecrets mFts mWots D >>= fun ωRest =>
              (simulateQ shared (detachedGame (extendSecrets (initBlindState topNd []) ωRest) Q adv)).run' ∅] := by
      have h1 := absorb_nv hD stEmpty topRootSite rfl
        (fun ω => (simulateQ shared (detachedGame ω Q adv)).run' ∅)
      simp_rw [hExtEmpty] at h1
      simp_rw [hinitEq]
      exact h1.symm
    rw [← probOutput_evalSPMF, hS, probOutput_evalSPMF]
  have hRHS :
      Pr[= true | BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
        runBlindGame mFts mWots Q adv tape >>= fun st =>
        sampleFullSecrets mFts mWots D >>= fun ωRest =>
          pure (blindBad st (extendSecrets st ωRest))] =
      Pr[= true | ($ᵗ Node : ProbComp Node) >>= fun topNd =>
        BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
        blindInteract (adv (nodeLo topNd)) Q (min Q LIFETIME) (initBlindState topNd tape) >>= fun r =>
        (match r.1 with
        | some (some forgery, remAfter) =>
            if r.2.log.Contains forgery.message forgery.signature then pure r.2
            else blindRunHash (cut (fun _ => 1) (verifyIdeal (forgery.message, nodeLo topNd, forgery.signature)) remAfter) r.2 >>= fun q => pure q.2
        | _ => pure r.2) >>= fun st =>
        sampleFullSecrets mFts mWots D >>= fun ωRest =>
          pure (blindBad st (extendSecrets st ωRest))] := by
    have hS :
        𝒮[BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
            runBlindGame mFts mWots Q adv tape >>= fun st =>
            sampleFullSecrets mFts mWots D >>= fun ωRest =>
              pure (blindBad st (extendSecrets st ωRest))] =
        𝒮[($ᵗ Node : ProbComp Node) >>= fun topNd =>
            BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
            blindInteract (adv (nodeLo topNd)) Q (min Q LIFETIME) (initBlindState topNd tape) >>= fun r =>
            (match r.1 with
            | some (some forgery, remAfter) =>
                if r.2.log.Contains forgery.message forgery.signature then pure r.2
                else blindRunHash (cut (fun _ => 1) (verifyIdeal (forgery.message, nodeLo topNd, forgery.signature)) remAfter) r.2 >>= fun q => pure q.2
            | _ => pure r.2) >>= fun st =>
            sampleFullSecrets mFts mWots D >>= fun ωRest =>
              pure (blindBad st (extendSecrets st ωRest))] := by
      have hStep : ∀ tape,
          (runBlindGame mFts mWots Q adv tape >>= fun st =>
            sampleFullSecrets mFts mWots D >>= fun ωRest =>
              pure (blindBad st (extendSecrets st ωRest))) =
          ($ᵗ Node : ProbComp Node) >>= fun topNd =>
            blindInteract (adv (nodeLo topNd)) Q (min Q LIFETIME) (initBlindState topNd tape) >>= fun r =>
            (match r.1 with
            | some (some forgery, remAfter) =>
                if r.2.log.Contains forgery.message forgery.signature then pure r.2
                else blindRunHash (cut (fun _ => 1) (verifyIdeal (forgery.message, nodeLo topNd, forgery.signature)) remAfter) r.2 >>= fun q => pure q.2
            | _ => pure r.2) >>= fun st =>
            sampleFullSecrets mFts mWots D >>= fun ωRest =>
              pure (blindBad st (extendSecrets st ωRest)) := by
        intro tape
        unfold runBlindGame
        simp only [bind_assoc]
      simp_rw [hStep]
      exact evalSPMF_bind_bind_swap (BgsOccupancy.sampleTape (min Q LIFETIME)) ($ᵗ Node) _
    rw [← probOutput_evalSPMF, hS, probOutput_evalSPMF]
  rw [hLHS, hRHS, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro topNd
  apply mul_le_mul' le_rfl
  set pk := nodeLo topNd
  set st0 : BlindState mFts mWots := initBlindState topNd []
  have hL2 : ∀ ωRest,
      (simulateQ shared (detachedGame (extendSecrets st0 ωRest) Q adv)).run' ∅ =
      (simulateQ shared (detachedInteract (extendSecrets st0 ωRest) (adv pk) Q (min Q LIFETIME) initDetState)).run st0.cache >>=
        fun p =>
          match p.1.1 with
          | some (some forgery, remAfter) =>
              if p.1.2.log.Contains forgery.message forgery.signature then pure (finalBad p.1.2)
              else (simulateQ shared (detachedRunHash (extendSecrets st0 ωRest)
                (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) p.1.2)).run p.2 >>=
                  fun q => pure (finalBad q.1.2)
          | _ => pure (finalBad p.1.2) := by
    intro ωRest
    have hpkEq : nodeLo ((extendSecrets st0 ωRest).v.nv topRootSite) = pk := by
      simp [st0, initBlindState, extendSecrets, pk]
    unfold detachedGame
    rw [hpkEq, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    apply congrArg (Bind.bind _); funext ⟨⟨res, st1⟩, c1⟩
    cases res with
    | none => simp
    | some pair =>
      rcases pair with ⟨osig, remAfter⟩
      cases osig with
      | none => simp
      | some forgery =>
        dsimp only; split_ifs
        · simp
        · rw [simulateQ_bind, StateT.run_bind, map_bind]
          apply congrArg (Bind.bind _); funext ⟨⟨_, st2⟩, _⟩; simp
  simp_rw [hL2]
  have hinitTape : ∀ tape, initBlindState (mFts := mFts) (mWots := mWots) topNd tape = { st0 with tapeRest := tape } :=
    fun _ => rfl
  simp_rw [hinitTape]
  let kBlind : BlindState mFts mWots → Option (Option (Forgery bgs4Sizes) × Nat) → ProbComp Bool :=
    fun st1 res =>
      (match res with
      | some (some forgery, remAfter) =>
          if st1.log.Contains forgery.message forgery.signature then pure st1
          else blindRunHash (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st1 >>= fun q => pure q.2
      | _ => pure st1) >>= fun st2 =>
      sampleFullSecrets mFts mWots D >>= fun ωRest =>
        pure (blindBad st2 (extendSecrets st2 ωRest))
  have hkTape : ∀ st' t res, kBlind { st' with tapeRest := t } res = kBlind st' res := by
    intro st' t res
    dsimp only [kBlind]
    cases res with
    | none => simp only [pure_bind]; rfl
    | some pair =>
      rcases pair with ⟨osig, remAfter⟩
      cases osig with
      | none => simp only [pure_bind]; rfl
      | some forgery =>
        dsimp only; split_ifs
        · simp only [pure_bind]; rfl
        · rw [map_blindRunHash_tapeRest]
          simp only [map_eq_pure_bind, bind_assoc, pure_bind]; rfl
  change _ ≤ Pr[= true | BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
    blindInteract (adv pk) Q (min Q LIFETIME) { st0 with tapeRest := tape } >>= fun r => kBlind r.2 r.1]
  apply blind_interact_ge_detached hD (adv pk) Q (min Q LIFETIME) (min Q LIFETIME) le_rfl
    st0 (fun _ => initDetState) (blindInv_init topNd []) (fun ωR => detDom_init topNd [] (extendSecrets st0 ωR))
    (fun ω p =>
      match p.1.1 with
      | some (some forgery, remAfter) =>
          if p.1.2.log.Contains forgery.message forgery.signature then pure (finalBad p.1.2)
          else (simulateQ shared (detachedRunHash ω
            (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) p.1.2)).run p.2 >>=
              fun q => pure (finalBad q.1.2)
      | _ => pure (finalBad p.1.2))
    kBlind hkTape
  intro st1 detSt1 res hi1 hd1
  dsimp only [kBlind]
  have hleaf : ∀ (stF : BlindState mFts mWots) (detStF : FullSecrets mFts mWots → DetState),
      BlindInv stF → (∀ ωR, DetDom stF (detStF (extendSecrets stF ωR)) (extendSecrets stF ωR)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωR => pure (finalBad (detStF (extendSecrets stF ωR)))] ≤
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωR => pure (blindBad stF (extendSecrets stF ωR))] := by
    intro stF detStF hiF hdF
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    apply ENNReal.tsum_le_tsum; intro ωR
    apply mul_le_mul' le_rfl
    simp only [probOutput_pure]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (finalBad_le_blindBad hiF (hdF ωR) h1.symm).symm h2
    · exact bot_le
    · exact le_rfl
  cases res with
  | none =>
    simp only [pure_bind]
    exact hleaf st1 detSt1 hi1 hd1
  | some pair =>
    rcases pair with ⟨osig, remAfter⟩
    cases osig with
    | none =>
      simp only [pure_bind]
      exact hleaf st1 detSt1 hi1 hd1
    | some forgery =>
      dsimp only
      have hlogEq : ∀ ωR, (detSt1 (extendSecrets st1 ωR)).log.Contains forgery.message forgery.signature ↔
          st1.log.Contains forgery.message forgery.signature :=
        fun ωR => by rw [(hd1 ωR).hlog]
      by_cases hlog : st1.log.Contains forgery.message forgery.signature
      · simp_rw [show ∀ ωR, (detSt1 (extendSecrets st1 ωR)).log.Contains forgery.message forgery.signature from
          fun ωR => (hlogEq ωR).mpr hlog]
        simp only [if_pos hlog, ↓reduceIte, pure_bind]
        exact hleaf st1 detSt1 hi1 hd1
      · simp_rw [show ∀ ωR, ¬ (detSt1 (extendSecrets st1 ωR)).log.Contains forgery.message forgery.signature from
          fun ωR h => hlog ((hlogEq ωR).mp h)]
        simp only [if_neg hlog, ↓reduceIte, bind_assoc, pure_bind]
        apply blind_runHash_ge_detached hD
          (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter)
          st1 detSt1 hi1 hd1
          (fun _ q => pure (finalBad q.1.2))
          (fun st2 _ => sampleFullSecrets mFts mWots D >>= fun ωR => pure (blindBad st2 (extendSecrets st2 ωR)))
        intro st2 detSt2 _ hi2 hd2
        exact hleaf st2 detSt2 hi2 hd2

end ShrincsGolfCandidate.Bgs4.Security.BlindGame
