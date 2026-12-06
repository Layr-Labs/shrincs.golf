import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Lib.FracCodec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# FROZEN `Cubic3S` (`C2+`, `S = 2,851 B`) Domain-Separated `HASH` Wire & Canonical Signature Codec

1. Little-endian 64-bit word packing (`packWords`, `unpackWord`, `mkQuery`, `queryTag`) and all 11
   pairwise-disjoint domain-separated `HASH` query constructors (Tags `0..10`, matching
   `CUBIC3S_SPEC.md` §4 & RV64IM `cubic3s_ref.py`), including 1-block `EXT-PAD` Tag `8` (`wirePadLeaf`)
   disjoint from 6-block normal `wireWotsPk` by `blocks = 1 ≠ 6`.
2. Canonical bit-exact `2,851`-byte signature codec (`ParsedSig`, `Encodable`, `encodeSig`, `decodeSig`)
   via `Lib.FracCodec`:
   - `[0, 1161)`: `SMALL` (`181` mixed-radix digits: `4` HT counters, `5` base-`141` step-1 `hi`,
     `172` base-`67` chain/Merkle `hi`), canonical `SMALL < ∏ smallRadices`.
   - `[1161, 1258)`: raw `97`-bit `R`.
   - `[1258, 1863)`: `5 × 121`-bit step-1 `lo`.
   - `[1863, 17967)`: `132 × 122`-bit chain `lo`.
   - `[17967, 22807)`: `40 × 121`-bit Merkle `lo`.
   - bit `22807`: zero pad bit (rejected if set).
   Main results: `decodeSig_encodeSig`, `encodeSig_of_decodeSig`, `decodeSig_encodable`, `decodeSig_inj`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Wire

open ShrincsGolf ShrincsGolfCandidate.Cubic3S ShrincsGolfCandidate.Lib
open scoped BigOperators

/-! ### 1. Word Packing, `mkQuery`, & `queryTag` -/

/-- Pack `k` little-endian 64-bit words into a `BitVec (64 * k)`. -/
def packWords (k : Nat) (w : Nat → BitVec 64) : BitVec (64 * k) :=
  BitVec.ofNat (64 * k) (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i))

/-- Extract the `j`-th little-endian 64-bit word from a bitvector. -/
def unpackWord {n : Nat} (v : BitVec n) (j : Nat) : BitVec 64 :=
  v.extractLsb' (64 * j) 64

private theorem sum_lt_pow (k : Nat) (w : Nat → BitVec 64) :
    (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) < 2 ^ (64 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have hw : (w k).toNat + 1 ≤ 2 ^ 64 := (w k).isLt
    calc
      (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) + (w k).toNat * 2 ^ (64 * k)
        < 2 ^ (64 * k) + (w k).toNat * 2 ^ (64 * k) := Nat.add_lt_add_right ih _
      _ = ((w k).toNat + 1) * 2 ^ (64 * k) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * k) := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (64 * k) * 2 ^ 64 := Nat.mul_comm _ _

theorem packWords_toNat (k : Nat) (w : Nat → BitVec 64) :
    (packWords k w).toNat = ∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i) := by
  simp only [packWords, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (sum_lt_pow k w)

theorem unpackWord_packWords (k : Nat) (w : Nat → BitVec 64) {j : Nat} (hj : j < k) :
    unpackWord (packWords k w) j = w j := by
  apply BitVec.eq_of_toNat_eq
  simp only [unpackWord, BitVec.extractLsb'_toNat, packWords_toNat, Nat.shiftRight_eq_div_pow]
  have hsplit : (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) =
      (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      (w j).toNat * 2 ^ (64 * j) +
      (∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * (j + 1 + i))) := by
    have h1 : k = (j + 1) + (k - (j + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsplit]
  have hlo : (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) < 2 ^ (64 * j) := sum_lt_pow j w
  have hhi : ∃ q, (∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * (j + 1 + i))) =
      q * 2 ^ 64 * 2 ^ (64 * j) := by
    refine ⟨∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * i), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hexp : 64 * (j + 1 + i) = 64 * i + 64 + 64 * j := by omega
    rw [hexp, pow_add, pow_add]
    ring
  rcases hhi with ⟨q, hq⟩
  rw [hq]
  have hcomb : (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      (w j).toNat * 2 ^ (64 * j) + q * 2 ^ 64 * 2 ^ (64 * j) =
      (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      ((w j).toNat + q * 2 ^ 64) * 2 ^ (64 * j) := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (64 * j)),
      Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (w j).isLt

theorem packWords_inj {k : Nat} {w₁ w₂ : Nat → BitVec 64}
    (h : packWords k w₁ = packWords k w₂) : ∀ j < k, w₁ j = w₂ j := by
  intro j hj
  rw [← unpackWord_packWords k w₁ hj, ← unpackWord_packWords k w₂ hj, h]

/-- Build a `b`-block `Query` from `8 * b` 64-bit words (`b ≥ 1`). -/
def mkQuery (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) : Query :=
  ⟨b - 1, BitVec.cast (by omega) (packWords (8 * b) w)⟩

@[simp] theorem mkQuery_blocks (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) :
    (mkQuery b hb w).blocks = b := by
  simp [mkQuery, Query.blocks]; omega

theorem query_word (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) {j : Nat} (hj : j < 8 * b) :
    unpackWord (mkQuery b hb w).2 j = w j := by
  have hcast : unpackWord (mkQuery b hb w).2 j = unpackWord (packWords (8 * b) w) j := by
    apply BitVec.eq_of_toNat_eq
    simp [mkQuery, unpackWord]
  rw [hcast, unpackWord_packWords (8 * b) w hj]

theorem mkQuery_word_eq {b : Nat} {hb : 1 ≤ b} {w₁ w₂ : Nat → BitVec 64}
    (h : mkQuery b hb w₁ = mkQuery b hb w₂) {j : Nat} (hj : j < 8 * b) : w₁ j = w₂ j := by
  rw [← query_word b hb w₁ hj, ← query_word b hb w₂ hj, h]

/-- Domain tag in byte `0` (`w0[0..7]`) of any query. -/
def queryTag (q : Query) : Nat := (q.2.extractLsb' 0 8).toNat

theorem queryTag_mkQuery (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) :
    queryTag (mkQuery b hb w) = (w 0).toNat % 256 := by
  have hw0 := query_word b hb w (by omega : 0 < 8 * b)
  have h8 : (mkQuery b hb w).2.extractLsb' 0 8 = (w 0).extractLsb' 0 8 := by
    rw [← hw0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [unpackWord, hi]
  rw [queryTag, h8]
  simp [BitVec.extractLsb'_toNat]

/-! ### 2. All 11 Domain-Separated `HASH` Query Constructors (Tags `0..10`) -/

/-- Helper: extract 64-bit word `j` from a 128-bit secret key half. -/
def bv128Word (x : BitVec 128) (j : Nat) : BitVec 64 := x.extractLsb' (64 * j) 64

/-- Helper: extract 64-bit word `j` from a 256-bit message. -/
def msgWord (m : Message) (j : Nat) : BitVec 64 := m.extractLsb' (64 * j) 64

/-- Tag `0`: `H_prf_msg` (1 block) — derives `R_0` from `SK_PRF` and `msg`. -/
def wirePrfMsg (skPrf : BitVec 128) (msg : Message) : Query :=
  mkQuery 1 (by decide) fun j =>
    match j with
    | 0 => BitVec.ofNat 64 TAG_PRF_MSG
    | 1 => bv128Word skPrf 0
    | 2 => bv128Word skPrf 1
    | 3 => msgWord msg 0
    | 4 => msgWord msg 1
    | 5 => msgWord msg 2
    | 6 => msgWord msg 3
    | _ => 0

/-- Tag `1`: `H_msg` (1 block) — hashes `(R97, msg)` to `(pos, path53, gate38, midRanks, termRank)`. -/
def wireHMsg (r : RVal) (msg : Message) : Query :=
  mkQuery 1 (by decide) fun j =>
    match j with
    | 0 => BitVec.ofNat 64 TAG_H_MSG
    | 1 => BitVec.ofNat 64 (r.toNat % 2 ^ 64)
    | 2 => BitVec.ofNat 64 (r.toNat / 2 ^ 64)
    | 3 => msgWord msg 0
    | 4 => msgWord msg 1
    | 5 => msgWord msg 2
    | 6 => msgWord msg 3
    | _ => 0

/-- Tag `2`: `H_fts_prf` (1 block, halved) — derives two 128-bit `SdT2` leaf seeds `(pair ∈ {0, 1})`. -/
def wireFtsPrf (pos who pair : Nat) (skSeed : BitVec 128) : Query :=
  mkQuery 1 (by decide) fun j =>
    match j with
    | 0 => BitVec.ofNat 64 (TAG_FTS_PRF + who * 2 ^ 8 + pair * 2 ^ 20)
    | 1 => BitVec.ofNat 64 pos
    | 2 => bv128Word skSeed 0
    | 3 => bv128Word skSeed 1
    | _ => 0

/-- Tag `3`: `H_fts_guard` (1 block) — one FTS guard chain step (`s ∈ 0..16`, `j ∈ 0..2`). -/
def wireFtsGuard (pos s j who idx st : Nat) (nd : Node) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64
             (TAG_FTS_GUARD + s * 2 ^ 8 + j * 2 ^ 13 + who * 2 ^ 16 +
              idx * 2 ^ 26 + st * 2 ^ 32 + nodeHiBit nd * 2 ^ 40)
    | 1 => BitVec.ofNat 64 pos
    | 2 => nodeLo0 nd
    | 3 => nodeLo1 nd
    | _ => 0

/-- Tag `4`: `H_fts_node` (1 block) — FTS internal merge (`s ∈ 0..16`, upper `u=3` at `s = 17, who = 0`). -/
def wireFtsNode (pos s j who pidx : Nat) (left right : Node) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64
             (TAG_FTS_NODE + s * 2 ^ 8 + j * 2 ^ 13 + who * 2 ^ 24 +
              pidx * 2 ^ 36 + nodeHiBit left * 2 ^ 40 + nodeHiBit right * 2 ^ 41)
    | 1 => BitVec.ofNat 64 pos
    | 2 => nodeLo0 left
    | 3 => nodeLo1 left
    | 4 => nodeLo0 right
    | 5 => nodeLo1 right
    | _ => 0

/-- Tag `5`: `H_fts_leaf` (1 block) — `SdT2` terminal leaf hash (`fts_drop_term_step = false`). -/
def wireFtsLeaf (pos who leaf : Nat) (nd : Node) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64 (TAG_FTS_LEAF + who * 2 ^ 8 + leaf * 2 ^ 20 + nodeHiBit nd * 2 ^ 40)
    | 1 => BitVec.ofNat 64 pos
    | 2 => nodeLo0 nd
    | 3 => nodeLo1 nd
    | _ => 0

/-- Tag `6`: `H_wots_prf` (1 block, halved) — derives two 128-bit HT WOTS chain seeds. -/
def wireWotsPrf (layer tree leaf pair : Nat) (skSeed : BitVec 128) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64 (TAG_WOTS_PRF + layer * 2 ^ 8 + leaf * 2 ^ 12 + pair * 2 ^ 24)
    | 1 => BitVec.ofNat 64 tree
    | 2 => bv128Word skSeed 0
    | 3 => bv128Word skSeed 1
    | _ => 0

/-- Tag `7`: `H_wots_chain` (1 block) — one HT WOTS chain step. -/
def wireWotsChain (layer tree leaf ci st : Nat) (nd : Node) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64
             (TAG_WOTS_CH + layer * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24 +
              st * 2 ^ 32 + nodeHiBit nd * 2 ^ 40)
    | 1 => BitVec.ofNat 64 tree
    | 2 => nodeLo0 nd
    | 3 => nodeLo1 nd
    | _ => 0

/-- Bitmask of bit `128` across a list of `Node` endpoints (`< 2^23` for `l ≤ 23`). -/
def nodesHiMask (eps : List Node) : Nat :=
  (List.range eps.length).foldl (fun acc i => acc + nodeHiBit (eps.getD i 0) * 2 ^ i) 0

/-- Tag `8` (normal, `6` blocks = `384 B`): `H_wots_pk` — hashes WOTS chain endpoints. -/
def wireWotsPk (layer tree leaf : Nat) (eps : List Node) : Query :=
  mkQuery 6 (by decide) fun k =>
    if k = 0 then
      BitVec.ofNat 64 (TAG_WOTS_PK + layer * 2 ^ 8 + leaf * 2 ^ 12 + nodesHiMask eps * 2 ^ 24)
    else if k = 1 then
      BitVec.ofNat 64 tree
    else
      let ci := (k - 2) / 2
      if ci < eps.length then
        let nd := eps.getD ci 0
        if (k - 2) % 2 = 0 then nodeLo0 nd else nodeLo1 nd
      else 0

/-- Tag `8` (`EXT-PAD`, `1` block = `64 B`): secret pad leaf on `L3` (`leaf ∈ [480, 512)`).
    Strictly disjoint from normal `wireWotsPk` by `blocks = 1 ≠ 6` AND `leaf ≥ 480`. -/
def wirePadLeaf (leaf : Nat) (s0 s1 : BitVec 128) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64 (TAG_WOTS_PK + 3 * 2 ^ 8 + leaf * 2 ^ 12)
    | 1 => 0
    | 2 => bv128Word s0 0
    | 3 => bv128Word s0 1
    | 4 => bv128Word s1 0
    | 5 => bv128Word s1 1
    | _ => 0

/-- Tag `9`: `H_ht_node` (1 block) — HT Merkle tree internal merge (`h ∈ 0..9`). -/
def wireHtNode (layer tree h node : Nat) (left right : Node) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64
             (TAG_HT_NODE + layer * 2 ^ 8 + h * 2 ^ 12 + node * 2 ^ 16 +
              nodeHiBit left * 2 ^ 40 + nodeHiBit right * 2 ^ 41)
    | 1 => BitVec.ofNat 64 tree
    | 2 => nodeLo0 left
    | 3 => nodeLo1 left
    | 4 => nodeLo0 right
    | 5 => nodeLo1 right
    | _ => 0

/-- Tag `10`: `H_wots` (1 block) — hashes merged child pair `(left, right)` + counter `ctr < 2^24`. -/
def wireHWots (layer tree leaf ctr : Nat) (left right : Node) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64
             (TAG_H_WOTS + layer * 2 ^ 8 + leaf * 2 ^ 12 + ctr * 2 ^ 24 +
              nodeHiBit left * 2 ^ 48 + nodeHiBit right * 2 ^ 49)
    | 1 => BitVec.ofNat 64 tree
    | 2 => nodeLo0 left
    | 3 => nodeLo1 left
    | 4 => nodeLo0 right
    | 5 => nodeLo1 right
    | _ => 0

/-! ### 3. Block Counts & Pairwise Tag Disjointness -/

@[simp] theorem wirePrfMsg_blocks (s m) : (wirePrfMsg s m).blocks = 1 := mkQuery_blocks 1 _ _
@[simp] theorem wireHMsg_blocks (r m) : (wireHMsg r m).blocks = 1 := mkQuery_blocks 1 _ _
@[simp] theorem wireFtsPrf_blocks (p w pr s) : (wireFtsPrf p w pr s).blocks = 1 := mkQuery_blocks 1 _ _
@[simp] theorem wireFtsGuard_blocks (p s j w i st n) : (wireFtsGuard p s j w i st n).blocks = 1 := mkQuery_blocks 1 _ _
@[simp] theorem wireFtsNode_blocks (p s j w pi l r) : (wireFtsNode p s j w pi l r).blocks = 1 := mkQuery_blocks 1 _ _
@[simp] theorem wireFtsLeaf_blocks (p w l n) : (wireFtsLeaf p w l n).blocks = 1 := mkQuery_blocks 1 _ _
@[simp] theorem wireWotsPrf_blocks (l t lf pr s) : (wireWotsPrf l t lf pr s).blocks = 1 := mkQuery_blocks 1 _ _
@[simp] theorem wireWotsChain_blocks (l t lf c st n) : (wireWotsChain l t lf c st n).blocks = 1 := mkQuery_blocks 1 _ _
@[simp] theorem wireWotsPk_blocks (l t lf eps) : (wireWotsPk l t lf eps).blocks = 6 := mkQuery_blocks 6 _ _
@[simp] theorem wirePadLeaf_blocks (lf s0 s1) : (wirePadLeaf lf s0 s1).blocks = 1 := mkQuery_blocks 1 _ _
@[simp] theorem wireHtNode_blocks (l t h nd lt rt) : (wireHtNode l t h nd lt rt).blocks = 1 := mkQuery_blocks 1 _ _
@[simp] theorem wireHWots_blocks (l t lf c lt rt) : (wireHWots l t lf c lt rt).blocks = 1 := mkQuery_blocks 1 _ _

theorem wirePadLeaf_ne_wireWotsPk (lf s0 s1 l t lf' eps) :
    wirePadLeaf lf s0 s1 ≠ wireWotsPk l t lf' eps := by
  intro h
  have hb := congrArg Query.blocks h
  simp at hb

@[simp] theorem queryTag_wirePrfMsg (s m) : queryTag (wirePrfMsg s m) = TAG_PRF_MSG := by
  rw [wirePrfMsg, queryTag_mkQuery]; simp [TAG_PRF_MSG]

@[simp] theorem queryTag_wireHMsg (r m) : queryTag (wireHMsg r m) = TAG_H_MSG := by
  rw [wireHMsg, queryTag_mkQuery]; simp [TAG_H_MSG]

@[simp] theorem queryTag_wireFtsPrf (p w pr s) : queryTag (wireFtsPrf p w pr s) = TAG_FTS_PRF := by
  rw [wireFtsPrf, queryTag_mkQuery]; simp only [BitVec.toNat_ofNat]; unfold TAG_FTS_PRF; omega

@[simp] theorem queryTag_wireFtsGuard (p s j w i st n) :
    queryTag (wireFtsGuard p s j w i st n) = TAG_FTS_GUARD := by
  rw [wireFtsGuard, queryTag_mkQuery]; simp only [BitVec.toNat_ofNat]; unfold TAG_FTS_GUARD; omega

@[simp] theorem queryTag_wireFtsNode (p s j w pi l r) :
    queryTag (wireFtsNode p s j w pi l r) = TAG_FTS_NODE := by
  rw [wireFtsNode, queryTag_mkQuery]; simp only [BitVec.toNat_ofNat]; unfold TAG_FTS_NODE; omega

@[simp] theorem queryTag_wireFtsLeaf (p w l n) : queryTag (wireFtsLeaf p w l n) = TAG_FTS_LEAF := by
  rw [wireFtsLeaf, queryTag_mkQuery]; simp only [BitVec.toNat_ofNat]; unfold TAG_FTS_LEAF; omega

@[simp] theorem queryTag_wireWotsPrf (l t lf pr s) :
    queryTag (wireWotsPrf l t lf pr s) = TAG_WOTS_PRF := by
  rw [wireWotsPrf, queryTag_mkQuery]; simp only [BitVec.toNat_ofNat]; unfold TAG_WOTS_PRF; omega

@[simp] theorem queryTag_wireWotsChain (l t lf c st n) :
    queryTag (wireWotsChain l t lf c st n) = TAG_WOTS_CH := by
  rw [wireWotsChain, queryTag_mkQuery]; simp only [BitVec.toNat_ofNat]; unfold TAG_WOTS_CH; omega

@[simp] theorem queryTag_wireWotsPk (l t lf eps) :
    queryTag (wireWotsPk l t lf eps) = TAG_WOTS_PK := by
  rw [wireWotsPk, queryTag_mkQuery]; simp only [↓reduceIte, BitVec.toNat_ofNat]; unfold TAG_WOTS_PK; omega

@[simp] theorem queryTag_wirePadLeaf (lf s0 s1) :
    queryTag (wirePadLeaf lf s0 s1) = TAG_WOTS_PK := by
  rw [wirePadLeaf, queryTag_mkQuery]; simp only [BitVec.toNat_ofNat]; unfold TAG_WOTS_PK; omega

@[simp] theorem queryTag_wireHtNode (l t h nd lt rt) :
    queryTag (wireHtNode l t h nd lt rt) = TAG_HT_NODE := by
  rw [wireHtNode, queryTag_mkQuery]; simp only [BitVec.toNat_ofNat]; unfold TAG_HT_NODE; omega

@[simp] theorem queryTag_wireHWots (l t lf c lt rt) :
    queryTag (wireHWots l t lf c lt rt) = TAG_H_WOTS := by
  rw [wireHWots, queryTag_mkQuery]; simp only [BitVec.toNat_ofNat]; unfold TAG_H_WOTS; omega

theorem bv128_eq_of_words {a b : BitVec 128}
    (h0 : bv128Word a 0 = bv128Word b 0) (h1 : bv128Word a 1 = bv128Word b 1) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h64 : i < 64
  · simpa [bv128Word, h64] using congrArg (fun v => v.getLsbD i) h0
  · have hsub : 64 + (i - 64) = i := by omega
    have hlt : i - 64 < 64 := by omega
    simpa [bv128Word, hlt, hsub] using congrArg (fun v => v.getLsbD (i - 64)) h1

theorem msg_eq_of_words {a b : Message}
    (h0 : msgWord a 0 = msgWord b 0) (h1 : msgWord a 1 = msgWord b 1)
    (h2 : msgWord a 2 = msgWord b 2) (h3 : msgWord a 3 = msgWord b 3) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases c0 : i < 64
  · simpa [msgWord, c0] using congrArg (fun v => v.getLsbD i) h0
  · by_cases c1 : i < 128
    · simpa [msgWord, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using
        congrArg (fun v => v.getLsbD (i - 64)) h1
    · by_cases c2 : i < 192
      · simpa [msgWord, show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega] using
          congrArg (fun v => v.getLsbD (i - 128)) h2
      · simpa [msgWord, show i - 192 < 64 by omega, show 192 + (i - 192) = i by omega] using
          congrArg (fun v => v.getLsbD (i - 192)) h3

theorem wirePrfMsg_inj {s1 s2 : BitVec 128} {m1 m2 : Message}
    (h : wirePrfMsg s1 m1 = wirePrfMsg s2 m2) : s1 = s2 ∧ m1 = m2 := by
  have w1 := mkQuery_word_eq h (j := 1) (by decide)
  have w2 := mkQuery_word_eq h (j := 2) (by decide)
  have w3 := mkQuery_word_eq h (j := 3) (by decide)
  have w4 := mkQuery_word_eq h (j := 4) (by decide)
  have w5 := mkQuery_word_eq h (j := 5) (by decide)
  have w6 := mkQuery_word_eq h (j := 6) (by decide)
  exact ⟨bv128_eq_of_words w1 w2, msg_eq_of_words w3 w4 w5 w6⟩

theorem wireHMsg_inj {r1 r2 : RVal} {m1 m2 : Message}
    (h : wireHMsg r1 m1 = wireHMsg r2 m2) : r1 = r2 ∧ m1 = m2 := by
  have w1 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 1) (by decide))
  have w2 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 2) (by decide))
  have w3 := mkQuery_word_eq h (j := 3) (by decide)
  have w4 := mkQuery_word_eq h (j := 4) (by decide)
  have w5 := mkQuery_word_eq h (j := 5) (by decide)
  have w6 := mkQuery_word_eq h (j := 6) (by decide)
  have hr1 := r1.isLt; have hr2 := r2.isLt
  simp only [BitVec.toNat_ofNat] at w1 w2
  have hr : r1 = r2 := BitVec.eq_of_toNat_eq (by omega)
  exact ⟨hr, msg_eq_of_words w3 w4 w5 w6⟩

private theorem nodeHiBit_lt (x : Node) : nodeHiBit x < 2 := by
  unfold nodeHiBit; cases nodeHi x <;> decide

private theorem nodeHi_of_hiBit_eq {x y : Node} (h : nodeHiBit x = nodeHiBit y) :
    nodeHi x = nodeHi y := by
  unfold nodeHiBit at h; cases hx : nodeHi x <;> cases hy : nodeHi y <;> simp_all

theorem wireFtsPrf_inj {p1 p2 w1 w2 pr1 pr2 : Nat} {s1 s2 : BitVec 128}
    (hp1 : p1 < 2 ^ 64) (hp2 : p2 < 2 ^ 64)
    (hw1 : w1 < 2 ^ 12) (hw2 : w2 < 2 ^ 12)
    (hpr1 : pr1 < 2 ^ 44) (hpr2 : pr2 < 2 ^ 44)
    (h : wireFtsPrf p1 w1 pr1 s1 = wireFtsPrf p2 w2 pr2 s2) :
    p1 = p2 ∧ w1 = w2 ∧ pr1 = pr2 ∧ s1 = s2 := by
  have w0 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 0) (by decide))
  have w1' := congrArg BitVec.toNat (mkQuery_word_eq h (j := 1) (by decide))
  have w2' := mkQuery_word_eq h (j := 2) (by decide)
  have w3' := mkQuery_word_eq h (j := 3) (by decide)
  simp only [BitVec.toNat_ofNat, TAG_FTS_PRF] at w0 w1'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w0
  rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2] at w1'
  exact ⟨w1', by omega, by omega, bv128_eq_of_words w2' w3'⟩

theorem wireFtsGuard_inj {p1 p2 s1 s2 j1 j2 w1 w2 i1 i2 st1 st2 : Nat} {n1 n2 : Node}
    (hp1 : p1 < 2 ^ 64) (hp2 : p2 < 2 ^ 64)
    (hs1 : s1 < 2 ^ 5) (hs2 : s2 < 2 ^ 5)
    (hj1 : j1 < 2 ^ 3) (hj2 : j2 < 2 ^ 3)
    (hw1 : w1 < 2 ^ 10) (hw2 : w2 < 2 ^ 10)
    (hi1 : i1 < 2 ^ 6) (hi2 : i2 < 2 ^ 6)
    (hst1 : st1 < 2 ^ 8) (hst2 : st2 < 2 ^ 8)
    (h : wireFtsGuard p1 s1 j1 w1 i1 st1 n1 = wireFtsGuard p2 s2 j2 w2 i2 st2 n2) :
    p1 = p2 ∧ s1 = s2 ∧ j1 = j2 ∧ w1 = w2 ∧ i1 = i2 ∧ st1 = st2 ∧ n1 = n2 := by
  have w0 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 0) (by decide))
  have w1' := congrArg BitVec.toNat (mkQuery_word_eq h (j := 1) (by decide))
  have w2' := mkQuery_word_eq h (j := 2) (by decide)
  have w3' := mkQuery_word_eq h (j := 3) (by decide)
  have hb1 := nodeHiBit_lt n1; have hb2 := nodeHiBit_lt n2
  simp only [BitVec.toNat_ofNat, TAG_FTS_GUARD] at w0 w1'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w0
  rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2] at w1'
  exact ⟨w1', by omega, by omega, by omega, by omega, by omega,
    node_eq_of_parts w2' w3' (nodeHi_of_hiBit_eq (by omega))⟩

theorem wireFtsNode_inj {p1 p2 s1 s2 j1 j2 w1 w2 pi1 pi2 : Nat} {l1 l2 r1 r2 : Node}
    (hp1 : p1 < 2 ^ 64) (hp2 : p2 < 2 ^ 64)
    (hs1 : s1 < 2 ^ 5) (hs2 : s2 < 2 ^ 5)
    (hj1 : j1 < 2 ^ 11) (hj2 : j2 < 2 ^ 11)
    (hw1 : w1 < 2 ^ 12) (hw2 : w2 < 2 ^ 12)
    (hpi1 : pi1 < 2 ^ 4) (hpi2 : pi2 < 2 ^ 4)
    (h : wireFtsNode p1 s1 j1 w1 pi1 l1 r1 = wireFtsNode p2 s2 j2 w2 pi2 l2 r2) :
    p1 = p2 ∧ s1 = s2 ∧ j1 = j2 ∧ w1 = w2 ∧ pi1 = pi2 ∧ l1 = l2 ∧ r1 = r2 := by
  have w0 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 0) (by decide))
  have w1' := congrArg BitVec.toNat (mkQuery_word_eq h (j := 1) (by decide))
  have w2' := mkQuery_word_eq h (j := 2) (by decide)
  have w3' := mkQuery_word_eq h (j := 3) (by decide)
  have w4' := mkQuery_word_eq h (j := 4) (by decide)
  have w5' := mkQuery_word_eq h (j := 5) (by decide)
  have hbl1 := nodeHiBit_lt l1; have hbl2 := nodeHiBit_lt l2
  have hbr1 := nodeHiBit_lt r1; have hbr2 := nodeHiBit_lt r2
  simp only [BitVec.toNat_ofNat, TAG_FTS_NODE] at w0 w1'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w0
  rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2] at w1'
  exact ⟨w1', by omega, by omega, by omega, by omega,
    node_eq_of_parts w2' w3' (nodeHi_of_hiBit_eq (by omega)),
    node_eq_of_parts w4' w5' (nodeHi_of_hiBit_eq (by omega))⟩

theorem wireFtsLeaf_inj {p1 p2 w1 w2 l1 l2 : Nat} {n1 n2 : Node}
    (hp1 : p1 < 2 ^ 64) (hp2 : p2 < 2 ^ 64)
    (hw1 : w1 < 2 ^ 12) (hw2 : w2 < 2 ^ 12)
    (hl1 : l1 < 2 ^ 20) (hl2 : l2 < 2 ^ 20)
    (h : wireFtsLeaf p1 w1 l1 n1 = wireFtsLeaf p2 w2 l2 n2) :
    p1 = p2 ∧ w1 = w2 ∧ l1 = l2 ∧ n1 = n2 := by
  have w0 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 0) (by decide))
  have w1' := congrArg BitVec.toNat (mkQuery_word_eq h (j := 1) (by decide))
  have w2' := mkQuery_word_eq h (j := 2) (by decide)
  have w3' := mkQuery_word_eq h (j := 3) (by decide)
  have hb1 := nodeHiBit_lt n1; have hb2 := nodeHiBit_lt n2
  simp only [BitVec.toNat_ofNat, TAG_FTS_LEAF] at w0 w1'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w0
  rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2] at w1'
  exact ⟨w1', by omega, by omega, node_eq_of_parts w2' w3' (nodeHi_of_hiBit_eq (by omega))⟩

theorem wireWotsPrf_inj {l1 l2 t1 t2 lf1 lf2 pr1 pr2 : Nat} {s1 s2 : BitVec 128}
    (hl1 : l1 < 2 ^ 4) (hl2 : l2 < 2 ^ 4)
    (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hlf1 : lf1 < 2 ^ 12) (hlf2 : lf2 < 2 ^ 12)
    (hpr1 : pr1 < 2 ^ 40) (hpr2 : pr2 < 2 ^ 40)
    (h : wireWotsPrf l1 t1 lf1 pr1 s1 = wireWotsPrf l2 t2 lf2 pr2 s2) :
    l1 = l2 ∧ t1 = t2 ∧ lf1 = lf2 ∧ pr1 = pr2 ∧ s1 = s2 := by
  have w0 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 0) (by decide))
  have w1' := congrArg BitVec.toNat (mkQuery_word_eq h (j := 1) (by decide))
  have w2' := mkQuery_word_eq h (j := 2) (by decide)
  have w3' := mkQuery_word_eq h (j := 3) (by decide)
  simp only [BitVec.toNat_ofNat, TAG_WOTS_PRF] at w0 w1'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w0
  rw [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at w1'
  exact ⟨by omega, w1', by omega, by omega, bv128_eq_of_words w2' w3'⟩

theorem wireWotsChain_inj {l1 l2 t1 t2 lf1 lf2 c1 c2 st1 st2 : Nat} {n1 n2 : Node}
    (hl1 : l1 < 2 ^ 4) (hl2 : l2 < 2 ^ 4)
    (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hlf1 : lf1 < 2 ^ 12) (hlf2 : lf2 < 2 ^ 12)
    (hc1 : c1 < 2 ^ 8) (hc2 : c2 < 2 ^ 8)
    (hst1 : st1 < 2 ^ 8) (hst2 : st2 < 2 ^ 8)
    (h : wireWotsChain l1 t1 lf1 c1 st1 n1 = wireWotsChain l2 t2 lf2 c2 st2 n2) :
    l1 = l2 ∧ t1 = t2 ∧ lf1 = lf2 ∧ c1 = c2 ∧ st1 = st2 ∧ n1 = n2 := by
  have w0 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 0) (by decide))
  have w1' := congrArg BitVec.toNat (mkQuery_word_eq h (j := 1) (by decide))
  have w2' := mkQuery_word_eq h (j := 2) (by decide)
  have w3' := mkQuery_word_eq h (j := 3) (by decide)
  have hb1 := nodeHiBit_lt n1; have hb2 := nodeHiBit_lt n2
  simp only [BitVec.toNat_ofNat, TAG_WOTS_CH] at w0 w1'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w0
  rw [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at w1'
  exact ⟨by omega, w1', by omega, by omega, by omega,
    node_eq_of_parts w2' w3' (nodeHi_of_hiBit_eq (by omega))⟩

private theorem nodesHiMask_eq_sum (eps : List Node) :
    nodesHiMask eps = ∑ i ∈ Finset.range eps.length, nodeHiBit (eps.getD i 0) * 2 ^ i := by
  unfold nodesHiMask
  suffices ∀ n acc, (List.range n).foldl (fun a i => a + nodeHiBit (eps.getD i 0) * 2 ^ i) acc =
      acc + ∑ i ∈ Finset.range n, nodeHiBit (eps.getD i 0) * 2 ^ i by
    simpa using this eps.length 0
  intro n
  induction n with
  | zero => intro acc; simp
  | succ n ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
    simp [Nat.add_assoc]

private theorem nodeHiBit_mul_eq (x : Node) (c : Nat) :
    nodeHiBit x * c = if nodeHi x then c else 0 := by
  unfold nodeHiBit; cases nodeHi x <;> simp

private theorem nodesHiMask_lt (eps : List Node) : nodesHiMask eps < 2 ^ eps.length := by
  rw [nodesHiMask_eq_sum]
  induction eps.length with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ, nodeHiBit_mul_eq]
    split_ifs <;> omega

private theorem testBit_nodesHiMask (eps : List Node) {i : Nat} (hi : i < eps.length) :
    (nodesHiMask eps).testBit i = nodeHi (eps.getD i 0) := by
  rw [nodesHiMask_eq_sum]
  have hsum : (∑ k ∈ Finset.range eps.length, nodeHiBit (eps.getD k 0) * 2 ^ k) =
      ∑ k ∈ Finset.range eps.length, if nodeHi (eps.getD k 0) then 2 ^ k else 0 :=
    Finset.sum_congr rfl fun k _ => nodeHiBit_mul_eq _ _
  rw [hsum]
  suffices ∀ n j, (∑ k ∈ Finset.range n, if nodeHi (eps.getD k 0) then 2 ^ k else 0).testBit j =
      (decide (j < n) && nodeHi (eps.getD j 0)) by
    simpa [hi] using this eps.length i
  intro n
  induction n with
  | zero => intro j; simp
  | succ n ih =>
    intro j
    rw [Finset.sum_range_succ]
    have hlo : (∑ k ∈ Finset.range n, if nodeHi (eps.getD k 0) then 2 ^ k else 0) < 2 ^ n := by
      clear ih
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, pow_succ]
        split_ifs <;> omega
    by_cases hbn : nodeHi (eps.getD n 0) = true
    · simp only [hbn, ↓reduceIte]
      by_cases hjn : j < n
      · have hmod : ((∑ k ∈ Finset.range n, if nodeHi (eps.getD k 0) then 2 ^ k else 0) + 2 ^ n) % 2 ^ n =
            ∑ k ∈ Finset.range n, if nodeHi (eps.getD k 0) then 2 ^ k else 0 := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlo]
        have htb := Nat.testBit_mod_two_pow
          ((∑ k ∈ Finset.range n, if nodeHi (eps.getD k 0) then 2 ^ k else 0) + 2 ^ n) n j
        simp only [hmod, hjn, decide_true, Bool.true_and] at htb
        rw [← htb, ih]
        simp [hjn, show j < n + 1 by omega]
      · by_cases heq : j = n
        · subst heq
          have hdiv : ((∑ k ∈ Finset.range j, if nodeHi (eps.getD k 0) then 2 ^ k else 0) + 2 ^ j) / 2 ^ j = 1 := by
            rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlo]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hbn]
          simp
        · have hgt : ¬ j < n + 1 := by omega
          have hlt2 : (∑ k ∈ Finset.range n, if nodeHi (eps.getD k 0) then 2 ^ k else 0) + 2 ^ n < 2 ^ j := by
            have : 2 ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            rw [pow_succ] at this; omega
          rw [Nat.testBit_lt_two_pow hlt2]
          simp [hgt]
    · have hbf : nodeHi (eps.getD n 0) = false := Bool.eq_false_iff.mpr hbn
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      by_cases hjn : j < n
      · simp [hjn, show j < n + 1 by omega]
      · by_cases heq : j = n
        · subst heq; rw [hbf]; simp
        · simp [hjn, show ¬ j < n + 1 by omega]

theorem wireWotsPk_inj {l1 l2 t1 t2 lf1 lf2 : Nat} {eps1 eps2 : List Node}
    (hl1 : l1 < 2 ^ 4) (hl2 : l2 < 2 ^ 4)
    (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hlf1 : lf1 < 2 ^ 12) (hlf2 : lf2 < 2 ^ 12)
    (helen : eps1.length = eps2.length) (he23 : eps1.length ≤ 23)
    (h : wireWotsPk l1 t1 lf1 eps1 = wireWotsPk l2 t2 lf2 eps2) :
    l1 = l2 ∧ t1 = t2 ∧ lf1 = lf2 ∧ eps1 = eps2 := by
  have w0 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 0) (by decide))
  have w1' := congrArg BitVec.toNat (mkQuery_word_eq h (j := 1) (by decide))
  have hm1 : nodesHiMask eps1 < 2 ^ 23 :=
    lt_of_lt_of_le (nodesHiMask_lt eps1) (Nat.pow_le_pow_right (by decide) he23)
  have hm2 : nodesHiMask eps2 < 2 ^ 23 :=
    lt_of_lt_of_le (nodesHiMask_lt eps2) (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [Nat.one_ne_zero, ↓reduceIte, BitVec.toNat_ofNat, TAG_WOTS_PK] at w0 w1'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w0
  rw [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at w1'
  have hmask : nodesHiMask eps1 = nodesHiMask eps2 := by omega
  refine ⟨by omega, w1', by omega, ?_⟩
  apply List.ext_getElem helen
  intro i h1 h2
  have hlo0 := mkQuery_word_eq h (j := 2 + 2 * i) (by omega)
  have hlo1 := mkQuery_word_eq h (j := 2 + 2 * i + 1) (by omega)
  have h0' : nodeLo0 (eps1.getD i 0) = nodeLo0 (eps2.getD i 0) := by
    simp only [show 2 + 2 * i ≠ 0 by omega, show 2 + 2 * i ≠ 1 by omega, ↓reduceIte,
      show (2 + 2 * i - 2) / 2 = i by omega, show (2 + 2 * i - 2) % 2 = 0 by omega, h1, h2] at hlo0
    exact hlo0
  have h1' : nodeLo1 (eps1.getD i 0) = nodeLo1 (eps2.getD i 0) := by
    simp only [show 2 + 2 * i + 1 ≠ 0 by omega, show 2 + 2 * i + 1 ≠ 1 by omega, ↓reduceIte,
      show (2 + 2 * i + 1 - 2) / 2 = i by omega, show (2 + 2 * i + 1 - 2) % 2 ≠ 0 by omega,
      h1, h2] at hlo1
    exact hlo1
  have hhi : nodeHi (eps1.getD i 0) = nodeHi (eps2.getD i 0) := by
    rw [← testBit_nodesHiMask eps1 h1, ← testBit_nodesHiMask eps2 h2, hmask]
  have hnd := node_eq_of_parts h0' h1' hhi
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using hnd

theorem wirePadLeaf_inj {lf1 lf2 : Nat} {s01 s02 s11 s12 : BitVec 128}
    (hlf1 : lf1 < 2 ^ 12) (hlf2 : lf2 < 2 ^ 12)
    (h : wirePadLeaf lf1 s01 s11 = wirePadLeaf lf2 s02 s12) :
    lf1 = lf2 ∧ s01 = s02 ∧ s11 = s12 := by
  have w0 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 0) (by decide))
  have w2' := mkQuery_word_eq h (j := 2) (by decide)
  have w3' := mkQuery_word_eq h (j := 3) (by decide)
  have w4' := mkQuery_word_eq h (j := 4) (by decide)
  have w5' := mkQuery_word_eq h (j := 5) (by decide)
  simp only [BitVec.toNat_ofNat, TAG_WOTS_PK] at w0
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w0
  exact ⟨by omega, bv128_eq_of_words w2' w3', bv128_eq_of_words w4' w5'⟩

theorem wireHtNode_inj {l1 l2 t1 t2 h1 h2 n1 n2 : Nat} {lt1 lt2 rt1 rt2 : Node}
    (hl1 : l1 < 2 ^ 4) (hl2 : l2 < 2 ^ 4)
    (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hh1 : h1 < 2 ^ 4) (hh2 : h2 < 2 ^ 4)
    (hn1 : n1 < 2 ^ 24) (hn2 : n2 < 2 ^ 24)
    (h : wireHtNode l1 t1 h1 n1 lt1 rt1 = wireHtNode l2 t2 h2 n2 lt2 rt2) :
    l1 = l2 ∧ t1 = t2 ∧ h1 = h2 ∧ n1 = n2 ∧ lt1 = lt2 ∧ rt1 = rt2 := by
  have w0 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 0) (by decide))
  have w1' := congrArg BitVec.toNat (mkQuery_word_eq h (j := 1) (by decide))
  have w2' := mkQuery_word_eq h (j := 2) (by decide)
  have w3' := mkQuery_word_eq h (j := 3) (by decide)
  have w4' := mkQuery_word_eq h (j := 4) (by decide)
  have w5' := mkQuery_word_eq h (j := 5) (by decide)
  have hbl1 := nodeHiBit_lt lt1; have hbl2 := nodeHiBit_lt lt2
  have hbr1 := nodeHiBit_lt rt1; have hbr2 := nodeHiBit_lt rt2
  simp only [BitVec.toNat_ofNat, TAG_HT_NODE] at w0 w1'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w0
  rw [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at w1'
  exact ⟨by omega, w1', by omega, by omega,
    node_eq_of_parts w2' w3' (nodeHi_of_hiBit_eq (by omega)),
    node_eq_of_parts w4' w5' (nodeHi_of_hiBit_eq (by omega))⟩

theorem wireHWots_inj {l1 l2 t1 t2 lf1 lf2 c1 c2 : Nat} {lt1 lt2 rt1 rt2 : Node}
    (hl1 : l1 < 2 ^ 4) (hl2 : l2 < 2 ^ 4)
    (ht1 : t1 < 2 ^ 64) (ht2 : t2 < 2 ^ 64)
    (hlf1 : lf1 < 2 ^ 12) (hlf2 : lf2 < 2 ^ 12)
    (hc1 : c1 < 2 ^ 24) (hc2 : c2 < 2 ^ 24)
    (h : wireHWots l1 t1 lf1 c1 lt1 rt1 = wireHWots l2 t2 lf2 c2 lt2 rt2) :
    l1 = l2 ∧ t1 = t2 ∧ lf1 = lf2 ∧ c1 = c2 ∧ lt1 = lt2 ∧ rt1 = rt2 := by
  have w0 := congrArg BitVec.toNat (mkQuery_word_eq h (j := 0) (by decide))
  have w1' := congrArg BitVec.toNat (mkQuery_word_eq h (j := 1) (by decide))
  have w2' := mkQuery_word_eq h (j := 2) (by decide)
  have w3' := mkQuery_word_eq h (j := 3) (by decide)
  have w4' := mkQuery_word_eq h (j := 4) (by decide)
  have w5' := mkQuery_word_eq h (j := 5) (by decide)
  have hbl1 := nodeHiBit_lt lt1; have hbl2 := nodeHiBit_lt lt2
  have hbr1 := nodeHiBit_lt rt1; have hbr2 := nodeHiBit_lt rt2
  simp only [BitVec.toNat_ofNat, TAG_H_WOTS] at w0 w1'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w0
  rw [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at w1'
  exact ⟨by omega, w1', by omega, by omega,
    node_eq_of_parts w2' w3' (nodeHi_of_hiBit_eq (by omega)),
    node_eq_of_parts w4' w5' (nodeHi_of_hiBit_eq (by omega))⟩

/-! ### 4. Canonical `2,851`-Byte Signature Codec (`ParsedSig`, `encodeSig`, `decodeSig`) -/

/-- Parsed (wire-view) `Cubic3S` signature: `R97`, `4` HT counters, `5` step-1, `132` chain, `40` Merkle. -/
structure ParsedSig where
  r      : RVal
  ctrsHt : Fin D_LAYERS → Nat
  step1  : Fin STEP1_SLOTS → Node
  chains : Fin CHAIN_SLOTS → Node
  merkle : Fin MERKLE_SLOTS → Node
  deriving DecidableEq

theorem ParsedSig.ext' {p q : ParsedSig} (h1 : p.r = q.r) (h2 : p.ctrsHt = q.ctrsHt)
    (h3 : p.step1 = q.step1) (h4 : p.chains = q.chains) (h5 : p.merkle = q.merkle) : p = q := by
  cases p; cases q; simp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5; rfl

/-- Canonical validity of a `ParsedSig` (counters in range, nodes in FRAC ranges). -/
def Encodable (p : ParsedSig) : Prop :=
  (∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val) ∧
  (∀ k : Fin STEP1_SLOTS, InStep1 (p.step1 k)) ∧
  (∀ k : Fin CHAIN_SLOTS, InChain (p.chains k)) ∧
  (∀ k : Fin MERKLE_SLOTS, InMerkle (p.merkle k))

/-- Reconstruct a 129-bit node from `lo : BitVec k` and `hi : Nat`. -/
def ofParts {k : Nat} (lo : BitVec k) (hi : Nat) : Node :=
  BitVec.ofNat 129 (lo.toNat + hi * 2 ^ k)

abbrev slotOfParts   (lo : BitVec 121) (hi : Nat) : Node := ofParts lo hi
abbrev chainOfParts  (lo : BitVec 122) (hi : Nat) : Node := ofParts lo hi
abbrev merkleOfParts (lo : BitVec 121) (hi : Nat) : Node := ofParts lo hi

private theorem slot_fits   : 141 * 2 ^ 121 ≤ 2 ^ 129 := by decide
private theorem chain_fits  : 67  * 2 ^ 122 ≤ 2 ^ 129 := by decide
private theorem merkle_fits : 67  * 2 ^ 121 ≤ 2 ^ 129 := by decide

theorem ofParts_toNat {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H) :
    (ofParts lo hi).toNat = lo.toNat + hi * 2 ^ k := by
  unfold ofParts
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := lo.isLt
  have h2 : hi * 2 ^ k + 2 ^ k ≤ H * 2 ^ k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  omega

theorem ofParts_lt {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H) :
    (ofParts lo hi).toNat < H * 2 ^ k := by
  rw [ofParts_toNat hk lo h]
  have h1 := lo.isLt
  have h2 : hi * 2 ^ k + 2 ^ k ≤ H * 2 ^ k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  omega

theorem ofParts_hi {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H) :
    (ofParts lo hi).toNat / 2 ^ k = hi := by
  rw [ofParts_toNat hk lo h, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]

theorem ofParts_extract {k : Nat} (x : Node) :
    ofParts (x.setWidth k) (x.toNat / 2 ^ k) = x := by
  apply BitVec.eq_of_toNat_eq
  unfold ofParts
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mul_comm, Nat.mod_add_div, Nat.mod_eq_of_lt x.isLt]

private theorem testBit_lo_add (a b n j : Nat) (ha : a < 2 ^ n) (hj : j < n) :
    (a + b * 2 ^ n).testBit j = a.testBit j := by
  have h1 : (a + b * 2 ^ n) % 2 ^ n = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have h2 := Nat.testBit_mod_two_pow (a + b * 2 ^ n) n j
  rw [h1] at h2
  rw [h2]; simp [hj]

theorem ofParts_getLsbD {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H)
    {j : Nat} (hj : j < k) : (ofParts lo hi).getLsbD j = lo.getLsbD j := by
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, ofParts_toNat hk lo h]
  exact testBit_lo_add _ _ _ _ lo.isLt hj

theorem inStep1_slotOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 141) :
    InStep1 (slotOfParts lo hi) := by
  have := ofParts_lt slot_fits lo h
  unfold InStep1 M_STEP1 STEP1_HI STEP1_LO_BITS; exact this

theorem inChain_chainOfParts (lo : BitVec 122) {hi : Nat} (h : hi < 67) :
    InChain (chainOfParts lo hi) := by
  have := ofParts_lt chain_fits lo h
  unfold InChain M_CHAIN FRAC_HI CHAIN_LO_BITS
  rw [show (134 : Nat) * 2 ^ 121 = 67 * 2 ^ 122 by norm_num]; exact this

theorem inMerkle_merkleOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 67) :
    InMerkle (merkleOfParts lo hi) := by
  have := ofParts_lt merkle_fits lo h
  unfold InMerkle M_MERKLE FRAC_HI MERKLE_LO_BITS
  rw [show (134 : Nat) * 2 ^ 120 = 67 * 2 ^ 121 by norm_num]; exact this

theorem hi_lt_of_inStep1 {x : Node} (h : InStep1 x) : x.toNat / 2 ^ 121 < 141 := by
  unfold InStep1 M_STEP1 STEP1_HI STEP1_LO_BITS at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr h

theorem hi_lt_of_inChain {x : Node} (h : InChain x) : x.toNat / 2 ^ 122 < 67 := by
  unfold InChain M_CHAIN FRAC_HI CHAIN_LO_BITS at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rw [show (67 : Nat) * 2 ^ 122 = 134 * 2 ^ 121 by norm_num]; exact h)

theorem hi_lt_of_inMerkle {x : Node} (h : InMerkle x) : x.toNat / 2 ^ 121 < 67 := by
  unfold InMerkle M_MERKLE FRAC_HI MERKLE_LO_BITS at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rw [show (67 : Nat) * 2 ^ 121 = 134 * 2 ^ 120 by norm_num]; exact h)

/-- `SMALL` digit `i` (`181` digits: `4` counters + `5` step-1 `hi` + `132` chain `hi` + `40` Merkle `hi`). -/
def SMALL_DIGITS : Nat := 181

def smallRadixAt (i : Nat) : Nat :=
  if i < D_LAYERS then htMaxCtr i else if i < 9 then WIRE_S1 else WIRE_HI

def smallRadicesFn : List Nat := List.ofFn fun i : Fin 181 => smallRadixAt i.val

theorem smallRadicesFn_eq : smallRadicesFn = smallRadices := by decide +kernel

def smallDigitAt (p : ParsedSig) (i : Nat) : Nat :=
  if h : i < D_LAYERS then p.ctrsHt ⟨i, h⟩
  else if h1 : i < 9 then (p.step1 ⟨i - 4, by unfold STEP1_SLOTS; unfold D_LAYERS at h; omega⟩).toNat / 2 ^ 121
  else if h2 : i < 141 then (p.chains ⟨i - 9, by unfold CHAIN_SLOTS; omega⟩).toNat / 2 ^ 122
  else if h3 : i < 181 then (p.merkle ⟨i - 141, by unfold MERKLE_SLOTS; omega⟩).toNat / 2 ^ 121
  else 0

def smallDigits (p : ParsedSig) : List Nat := List.ofFn fun i : Fin 181 => smallDigitAt p i.val

def smallOf (p : ParsedSig) : Nat := FracCodec.encode smallRadices (smallDigits p)

private theorem getD_ofFn' {n : Nat} (f : Fin n → Nat) {i : Nat} (hi : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem valid_iff_getD : ∀ (rs xs : List Nat), FracCodec.valid rs xs = true ↔
    xs.length = rs.length ∧ ∀ i < xs.length, xs.getD i 0 < rs.getD i 0
  | [], [] => by simp [FracCodec.valid]
  | [], _ :: _ => by simp [FracCodec.valid]
  | _ :: _, [] => by simp [FracCodec.valid]
  | r :: rs, x :: xs => by
    rw [FracCodec.valid_cons, valid_iff_getD rs xs]
    constructor
    · rintro ⟨hx, hl, hi⟩
      refine ⟨by simp [hl], fun i hi' => ?_⟩
      cases i with
      | zero => simpa using hx
      | succ i => simpa using hi i (by simpa using hi')
    · rintro ⟨hl, hi⟩
      refine ⟨by simpa using hi 0 (by simp), by simpa using hl, fun i hi' => ?_⟩
      simpa using hi (i + 1) (by simpa using hi')

theorem valid_smallDigits {p : ParsedSig} (hp : Encodable p) :
    FracCodec.valid smallRadices (smallDigits p) = true := by
  rw [← smallRadicesFn_eq, valid_iff_getD]
  refine ⟨by simp only [smallDigits, smallRadicesFn, List.length_ofFn], fun i hi => ?_⟩
  have hi' : i < 181 := by simpa only [smallDigits, List.length_ofFn] using hi
  rw [smallDigits, smallRadicesFn, getD_ofFn' _ hi', getD_ofFn' _ hi']
  dsimp only
  unfold smallDigitAt smallRadixAt
  obtain ⟨hc, hs, hch, hmk⟩ := hp
  by_cases h4 : i < D_LAYERS
  · rw [dif_pos h4, if_pos h4]; exact hc ⟨i, h4⟩
  · rw [dif_neg h4, if_neg h4]
    unfold WIRE_S1 WIRE_HI
    by_cases h9 : i < 9
    · rw [dif_pos h9, if_pos h9]; exact hi_lt_of_inStep1 (hs _)
    · rw [dif_neg h9, if_neg h9]
      by_cases h141 : i < 141
      · rw [dif_pos h141]; exact hi_lt_of_inChain (hch _)
      · rw [dif_neg h141, dif_pos hi']; exact hi_lt_of_inMerkle (hmk _)

theorem smallOf_lt {p : ParsedSig} (hp : Encodable p) : smallOf p < 2 ^ SMALL_BITS :=
  lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits hp)) smallRadices_prod_lt.le

/-- Construct a `BitVec n` from a Boolean bit predicate `f : Nat → Bool`. -/
def bitVecOfFn (n : Nat) (f : Nat → Bool) : BitVec n :=
  BitVec.ofNat n (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0)

private theorem testBit_sum_pow (n : Nat) (f : Nat → Bool) (j : Nat) :
    (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0).testBit j = (decide (j < n) && f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlt : (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0) < 2 ^ n := by
      clear ih
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, pow_succ]
        split_ifs <;> omega
    by_cases hfn : f n = true
    · simp only [hfn, ↓reduceIte]
      by_cases hjn : j < n
      · have h1 := testBit_lo_add (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0) 1 n j hlt hjn
        rw [Nat.one_mul] at h1
        rw [h1, ih]
        simp [hjn, show j < n + 1 by omega]
      · by_cases heq : j = n
        · subst heq
          have hdiv : ((∑ i ∈ Finset.range j, if f i then 2 ^ i else 0) + 2 ^ j) / 2 ^ j = 1 := by
            rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hfn]
        · have hgt : ¬ j < n + 1 := by omega
          have hlt2 : (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0) + 2 ^ n < 2 ^ j := by
            have : 2 ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            rw [pow_succ] at this; omega
          simp [Nat.testBit_lt_two_pow hlt2, hgt]
    · simp only [hfn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      by_cases hjn : j < n
      · simp [hjn, show j < n + 1 by omega]
      · by_cases heq : j = n
        · subst heq; simp [hfn]
        · simp [hjn, show ¬ j < n + 1 by omega]

theorem getLsbD_bitVecOfFn (n : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    (bitVecOfFn n f).getLsbD i = f i := by
  rw [bitVecOfFn, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
      testBit_sum_pow, decide_eq_true hi, Bool.true_and]

/-- Bit `i` of the canonical `2,851`-byte `Cubic3S` signature (`CUBIC3S_SPEC.md` §2). -/
def sigBit (p : ParsedSig) (i : Nat) : Bool :=
  if i < 1161 then (smallOf p).testBit i
  else if i < 1258 then p.r.getLsbD (i - 1161)
  else if i < 1863 then
    let k := (i - 1258) / 121
    if hk : k < STEP1_SLOTS then (p.step1 ⟨k, hk⟩).getLsbD ((i - 1258) % 121) else false
  else if i < 17967 then
    let k := (i - 1863) / 122
    if hk : k < CHAIN_SLOTS then (p.chains ⟨k, hk⟩).getLsbD ((i - 1863) % 122) else false
  else if i < 22807 then
    let k := (i - 17967) / 121
    if hk : k < MERKLE_SLOTS then (p.merkle ⟨k, hk⟩).getLsbD ((i - 17967) % 121) else false
  else false

def encodeSig (p : ParsedSig) : Bytes S_BYTES :=
  bitVecOfFn (8 * S_BYTES) (sigBit p)

/-- Canonical decoder for `2,851`-byte `Cubic3S` signatures; rejects pad bit `= 1` or `SMALL ≥ ∏ rs`. -/
def decodeSig (sig : Bytes S_BYTES) : Option ParsedSig :=
  if sig.getLsbD 22807 = false then
    match FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1161).toNat with
    | none => none
    | some ds => some {
        r      := sig.extractLsb' 1161 97
        ctrsHt := fun l => ds.getD l.val 0
        step1  := fun k => slotOfParts (sig.extractLsb' (1258 + 121 * k.val) 121) (ds.getD (4 + k.val) 0)
        chains := fun k => chainOfParts (sig.extractLsb' (1863 + 122 * k.val) 122) (ds.getD (9 + k.val) 0)
        merkle := fun k => merkleOfParts (sig.extractLsb' (17967 + 121 * k.val) 121) (ds.getD (141 + k.val) 0) }
  else none

theorem getLsbD_encodeSig (p : ParsedSig) (i : Nat) (hi : i < 8 * S_BYTES) :
    (encodeSig p).getLsbD i = sigBit p i :=
  getLsbD_bitVecOfFn (8 * S_BYTES) (sigBit p) i hi

private theorem extract_small {p : ParsedSig} (hp : Encodable p) :
    ((encodeSig p).extractLsb' 0 1161).toNat = smallOf p := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases hj : j < 1161
  · rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [hj, sigBit]
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (smallOf_lt hp)
      (Nat.pow_le_pow_right (by decide) (by unfold SMALL_BITS; omega)))).symm

private theorem getD_smallDigits {p : ParsedSig} {i : Nat} (hi : i < 181) :
    (smallDigits p).getD i 0 = smallDigitAt p i := by
  rw [smallDigits, getD_ofFn' _ hi]

theorem decodeSig_encodeSig (p : ParsedSig) (hp : Encodable p) :
    decodeSig (encodeSig p) = some p := by
  have hpad : (encodeSig p).getLsbD 22807 = false := by
    rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [sigBit]
  unfold decodeSig
  rw [if_pos hpad, extract_small hp, smallOf, FracCodec.decodeChecked_encode (valid_smallDigits hp)]
  dsimp only
  congr 1
  apply ParsedSig.ext'
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [hj, sigBit, show ¬ (1161 + j < 1161) by omega, show 1161 + j < 1258 by omega]
  · funext l
    show (smallDigits p).getD l.val 0 = p.ctrsHt l
    rw [getD_smallDigits (by have := l.isLt; unfold D_LAYERS at this; omega)]
    simp [smallDigitAt, l.isLt]
  · funext k
    have hk := k.isLt; unfold STEP1_SLOTS at hk
    show slotOfParts _ _ = p.step1 k
    have he : (encodeSig p).extractLsb' (1258 + 121 * k.val) 121 = (p.step1 k).setWidth 121 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
          getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
      simp only [hj, decide_true, Bool.true_and, sigBit,
        show ¬ (1258 + 121 * k.val + j < 1161) by omega,
        show ¬ (1258 + 121 * k.val + j < 1258) by omega,
        show 1258 + 121 * k.val + j < 1863 by omega, ↓reduceIte]
      have hdiv : (1258 + 121 * k.val + j - 1258) / 121 = k.val := by omega
      have hmod : (1258 + 121 * k.val + j - 1258) % 121 = j := by omega
      simp [hdiv, hmod, k.isLt]
    rw [he, getD_smallDigits (by omega)]
    simp only [smallDigitAt, show ¬ (4 + k.val < D_LAYERS) by unfold D_LAYERS; omega,
      show 4 + k.val < 9 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact ofParts_extract (p.step1 k)
  · funext k
    have hk := k.isLt; unfold CHAIN_SLOTS at hk
    show chainOfParts _ _ = p.chains k
    have he : (encodeSig p).extractLsb' (1863 + 122 * k.val) 122 = (p.chains k).setWidth 122 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
          getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
      simp only [hj, decide_true, Bool.true_and, sigBit,
        show ¬ (1863 + 122 * k.val + j < 1161) by omega,
        show ¬ (1863 + 122 * k.val + j < 1258) by omega,
        show ¬ (1863 + 122 * k.val + j < 1863) by omega,
        show 1863 + 122 * k.val + j < 17967 by omega, ↓reduceIte]
      have hdiv : (1863 + 122 * k.val + j - 1863) / 122 = k.val := by omega
      have hmod : (1863 + 122 * k.val + j - 1863) % 122 = j := by omega
      simp [hdiv, hmod, k.isLt]
    rw [he, getD_smallDigits (by omega)]
    simp only [smallDigitAt, show ¬ (9 + k.val < D_LAYERS) by unfold D_LAYERS; omega,
      show ¬ (9 + k.val < 9) by omega, show 9 + k.val < 141 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact ofParts_extract (p.chains k)
  · funext k
    have hk := k.isLt; unfold MERKLE_SLOTS at hk
    show merkleOfParts _ _ = p.merkle k
    have he : (encodeSig p).extractLsb' (17967 + 121 * k.val) 121 = (p.merkle k).setWidth 121 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
          getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
      simp only [hj, decide_true, Bool.true_and, sigBit,
        show ¬ (17967 + 121 * k.val + j < 1161) by omega,
        show ¬ (17967 + 121 * k.val + j < 1258) by omega,
        show ¬ (17967 + 121 * k.val + j < 1863) by omega,
        show ¬ (17967 + 121 * k.val + j < 17967) by omega,
        show 17967 + 121 * k.val + j < 22807 by omega, ↓reduceIte]
      have hdiv : (17967 + 121 * k.val + j - 17967) / 121 = k.val := by omega
      have hmod : (17967 + 121 * k.val + j - 17967) % 121 = j := by omega
      simp [hdiv, hmod, k.isLt]
    rw [he, getD_smallDigits (by omega)]
    simp only [smallDigitAt, show ¬ (141 + k.val < D_LAYERS) by unfold D_LAYERS; omega,
      show ¬ (141 + k.val < 9) by omega, show ¬ (141 + k.val < 141) by omega,
      show 141 + k.val < 181 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact ofParts_extract (p.merkle k)

theorem smallRadices_pos : ∀ r ∈ smallRadices, 0 < r := by
  rw [← smallRadicesFn_eq]
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  simp only [smallRadicesFn, List.getElem_ofFn]
  unfold smallRadixAt; split_ifs
  · exact htMaxCtr_pos _
  · decide
  · decide

theorem decodeSig_fields {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    ∃ ds, FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1161).toNat = some ds ∧
      sig.getLsbD 22807 = false ∧
      p.r = sig.extractLsb' 1161 97 ∧
      (∀ l, p.ctrsHt l = ds.getD l.val 0) ∧
      (∀ k, p.step1 k = slotOfParts (sig.extractLsb' (1258 + 121 * k.val) 121) (ds.getD (4 + k.val) 0)) ∧
      (∀ k, p.chains k = chainOfParts (sig.extractLsb' (1863 + 122 * k.val) 122) (ds.getD (9 + k.val) 0)) ∧
      (∀ k, p.merkle k = merkleOfParts (sig.extractLsb' (17967 + 121 * k.val) 121) (ds.getD (141 + k.val) 0)) := by
  unfold decodeSig at h
  split_ifs at h with hpad
  generalize hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1161).toNat = dso at h
  cases dso with
  | none => simp at h
  | some ds =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨ds, rfl, hpad, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem decoded_digits_lt {sig : Bytes S_BYTES} {ds : List Nat}
    (hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1161).toNat = some ds) :
    FracCodec.encode smallRadices ds = (sig.extractLsb' 0 1161).toNat ∧ ds.length = 181 ∧
      (∀ i < 181, ds.getD i 0 < smallRadixAt i) ∧
      (∀ i, 4 ≤ i → i < 9 → ds.getD i 0 < 141) ∧
      (∀ i, 9 ≤ i → i < 181 → ds.getD i 0 < 67) := by
  obtain ⟨henc, hval⟩ := FracCodec.encode_of_decodeChecked hds
  rw [← smallRadicesFn_eq, valid_iff_getD] at hval
  obtain ⟨hlen, hlt⟩ := hval
  have hlen181 : ds.length = 181 := by rw [hlen]; simp only [smallRadicesFn, List.length_ofFn]
  have hdlt : ∀ i < 181, ds.getD i 0 < smallRadixAt i := fun i hi => by
    have := hlt i (by omega)
    rwa [smallRadicesFn, getD_ofFn' _ hi] at this
  refine ⟨henc, hlen181, hdlt, fun i h4 hi => ?_, fun i h9 hi => ?_⟩
  · have := hdlt i (by omega)
    unfold smallRadixAt D_LAYERS WIRE_S1 at this
    rw [if_neg (by omega), if_pos hi] at this; exact this
  · have := hdlt i hi
    unfold smallRadixAt D_LAYERS WIRE_HI at this
    rw [if_neg (by omega), if_neg (by omega)] at this; exact this

theorem decodeSig_encodable {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    Encodable p := by
  obtain ⟨ds, hds, _, _, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨_, _, hlt, hslo, hhi⟩ := decoded_digits_lt hds
  refine ⟨fun l => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [hc]
    have h1 := hlt l.val (by have := l.isLt; unfold D_LAYERS at this; omega)
    simpa [smallRadixAt, l.isLt] using h1
  · rw [hs1]
    have hk := k.isLt; unfold STEP1_SLOTS at hk
    exact inStep1_slotOfParts _ (hslo (4 + k.val) (by omega) (by omega))
  · rw [hch]
    have hk := k.isLt; unfold CHAIN_SLOTS at hk
    exact inChain_chainOfParts _ (hhi (9 + k.val) (by omega) (by omega))
  · rw [hmk]
    have hk := k.isLt; unfold MERKLE_SLOTS at hk
    exact inMerkle_merkleOfParts _ (hhi (141 + k.val) (by omega) (by omega))

theorem encodeSig_of_decodeSig {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    encodeSig p = sig := by
  obtain ⟨ds, hds, hpad, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨henc, hlen181, _, hslo, hhi⟩ := decoded_digits_lt hds
  have hdig : smallDigits p = ds := by
    apply List.ext_getElem
    · simp only [smallDigits, List.length_ofFn, hlen181]
    · intro i h1 h2
      have hi : i < 181 := by simpa only [smallDigits, List.length_ofFn] using h1
      have hget : ds[i] = ds.getD i 0 := by simp [List.getD_eq_getElem?_getD, h2]
      rw [hget]
      simp only [smallDigits, List.getElem_ofFn, smallDigitAt]
      by_cases h4 : i < D_LAYERS
      · rw [dif_pos h4, hc]
      · rw [dif_neg h4]
        unfold D_LAYERS at h4
        by_cases h9 : i < 9
        · rw [dif_pos h9, hs1]
          dsimp only
          rw [show 4 + (i - 4) = i by omega]
          exact ofParts_hi slot_fits _ (hslo i (by omega) h9)
        · rw [dif_neg h9]
          by_cases h141 : i < 141
          · rw [dif_pos h141, hch]
            dsimp only
            rw [show 9 + (i - 9) = i by omega]
            exact ofParts_hi chain_fits _ (hhi i (by omega) hi)
          · rw [dif_neg h141, dif_pos hi, hmk]
            dsimp only
            rw [show 141 + (i - 141) = i by omega]
            exact ofParts_hi merkle_fits _ (hhi i (by omega) hi)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_encodeSig _ _ hi]
  unfold S_BYTES at hi
  unfold sigBit
  by_cases c0 : i < 1161
  · rw [if_pos c0, smallOf, hdig, henc, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    simp [c0]
  · rw [if_neg c0]
    by_cases c1 : i < 1258
    · rw [if_pos c1, hr, BitVec.getLsbD_extractLsb']
      simp [show i - 1161 < 97 by omega, show 1161 + (i - 1161) = i by omega]
    · rw [if_neg c1]
      by_cases c2 : i < 1863
      · rw [if_pos c2]
        have hk : (i - 1258) / 121 < STEP1_SLOTS := by unfold STEP1_SLOTS; omega
        simp only [dif_pos hk, hs1]
        rw [ofParts_getLsbD slot_fits _ (hslo _ (by omega) (by unfold STEP1_SLOTS at hk; omega))
            (Nat.mod_lt _ (by decide)), BitVec.getLsbD_extractLsb']
        simp only [show (i - 1258) % 121 < 121 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
        exact congrArg sig.getLsbD (by omega)
      · rw [if_neg c2]
        by_cases c3 : i < 17967
        · rw [if_pos c3]
          have hk : (i - 1863) / 122 < CHAIN_SLOTS := by unfold CHAIN_SLOTS; omega
          simp only [dif_pos hk, hch]
          rw [ofParts_getLsbD chain_fits _ (hhi _ (by omega) (by unfold CHAIN_SLOTS at hk; omega))
              (Nat.mod_lt _ (by decide)), BitVec.getLsbD_extractLsb']
          simp only [show (i - 1863) % 122 < 122 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
          exact congrArg sig.getLsbD (by omega)
        · rw [if_neg c3]
          by_cases c4 : i < 22807
          · rw [if_pos c4]
            have hk : (i - 17967) / 121 < MERKLE_SLOTS := by unfold MERKLE_SLOTS; omega
            simp only [dif_pos hk, hmk]
            rw [ofParts_getLsbD merkle_fits _ (hhi _ (by omega) (by unfold MERKLE_SLOTS at hk; omega))
                (Nat.mod_lt _ (by decide)), BitVec.getLsbD_extractLsb']
            simp only [show (i - 17967) % 121 < 121 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
            exact congrArg sig.getLsbD (by omega)
          · rw [if_neg c4]
            have hi22807 : i = 22807 := by omega
            subst hi22807; exact hpad.symm

theorem decodeSig_inj {s1 s2 : Bytes S_BYTES} {p : ParsedSig}
    (h1 : decodeSig s1 = some p) (h2 : decodeSig s2 = some p) : s1 = s2 := by
  rw [← encodeSig_of_decodeSig h1, encodeSig_of_decodeSig h2]

end ShrincsGolfCandidate.Cubic3S.Wire
