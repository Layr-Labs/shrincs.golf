/-
Big rung, frozen design A39-3312: parameters of `big/SPEC.md` section 2 and every count of sections 9-11
(and `big/PARAMS.md` 2) that is plain arithmetic on them, each closed by `decide` or `rfl`.
Promoted from `Skeleton/Params.lean` (same names, same statements, namespace `BigRung.Spec`); the
per-class call counts of section 11 and the frozen tail-bit offsets of 9.2 are added at the end.
A module that needs one of these numbers cites the theorem; it does not retype the literal.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import ShrincsGolfCandidate.BigRung.Cover.Defs

namespace ShrincsGolfCandidate.BigRung.Spec

open Finset

/-! ### Hypertree -/

/-- One hypertree layer (`big/SPEC.md` section 2). The frozen set has one radix per layer. -/
structure Layer where
  /-- `h_i`: height of the trees of the layer -/
  height : ℕ
  /-- `l_i`: chains of a one-time key -/
  chains : ℕ
  /-- `w_i`: positions of a chain, `0 .. w_i - 1` -/
  radix : ℕ
  /-- `V_i`: required digit sum, the verifier's chain steps in the layer -/
  digitSum : ℕ
  /-- `s_i`: chains `0 .. s_i - 1` take their digits from the low word of the layer digest -/
  split : ℕ
  /-- `b_i`: bits of the transmitted layer counter -/
  counterBits : ℕ
  deriving DecidableEq

/-- Layers 0, 1, 2. -/
def lowerLayer : Layer := ⟨10, 23, 37, 414, 12, 23⟩
/-- Layer 3, the top layer; its only tree is the key-generation tree. -/
def topLayer : Layer := ⟨9, 24, 31, 360, 12, 23⟩

/-- Number of layers `d`. -/
abbrev LAYERS : ℕ := 4

/-- Layers bottom-up: layer 0 signs the few-time public key. -/
def layer : Fin LAYERS → Layer := ![lowerLayer, lowerLayer, lowerLayer, topLayer]

/-- `H`: bits of the hypertree index. -/
def HYPERTREE_BITS : ℕ := 39

/-- `o_i = h_0 + ... + h_{i-1}`. -/
def offset : Fin LAYERS → ℕ := ![0, 10, 20, 30]

/-- Bits of a one-time key index of layer `i`: there are `2 ^ keyBits i` keys in the layer. -/
def keyBits (i : Fin LAYERS) : ℕ := HYPERTREE_BITS - offset i

theorem offset_eq (i : Fin LAYERS) :
    offset i = ∑ j : Fin LAYERS, if j < i then (layer j).height else 0 := by
  revert i; decide

theorem height_sum : ∑ i : Fin LAYERS, (layer i).height = HYPERTREE_BITS := by decide

theorem keyBits_values : keyBits 0 = 39 ∧ keyBits 1 = 29 ∧ keyBits 2 = 19 ∧ keyBits 3 = 9 := by
  decide

/-- Blocks of the one-time public-key compression (class OPK): `ceil((8 + 16 l + ceil(l / 8)) / 64)`. -/
def opkBlocks (L : Layer) : ℕ := (8 + 16 * L.chains + (L.chains + 7) / 8 + 63) / 64

theorem opkBlocks_values : opkBlocks lowerLayer = 6 ∧ opkBlocks topLayer = 7 := by decide

/-- The two-word decode needs both radix products below `2^64` (`big/SPEC.md` section 2). -/
theorem radix_products_fit (i : Fin LAYERS) :
    (layer i).radix ^ (layer i).split ≤ 2 ^ 64 ∧
      (layer i).radix ^ ((layer i).chains - (layer i).split) ≤ 2 ^ 64 := by
  revert i; decide

/-- The security analysis needs `l_i ≥ 2` and `V_i > 0` (`big/SECURITY.md` 3, 4). -/
theorem layer_security_side (i : Fin LAYERS) :
    2 ≤ (layer i).chains ∧ 0 < (layer i).digitSum ∧
      (layer i).digitSum ≤ (layer i).chains * ((layer i).radix - 1) := by
  revert i; decide

/-! ### Few-time forest -/

/-- `kt`: trees of the forest of one instance. -/
def FOREST_TREES : ℕ := 4
/-- `a`: height of a forest tree; `n = 2^a` children. -/
def FOREST_HEIGHT : ℕ := 7
/-- `n`. -/
def CHILDREN : ℕ := 2 ^ FOREST_HEIGHT

/-- The HG-WOTS child `(k, s, w, d_g, j, w2, d_h) = (7, 3, 32, 31, 5, 16, 25)`, in the parameter type of
the cover certificate (`BigRung/Cover`). -/
def child : Cover.Params := ⟨7, 3, 32, 31, 5, 16, 25⟩

/-- `|C|`: codewords of a child (`Cover.Pattern.card_codeword` proves this count). -/
def CODEWORDS : ℕ := 118119665664
/-- `rb`: bits of a rank field. -/
def RANK_BITS : ℕ := 37
/-- `m = k - j`: revealed groups of a codeword. -/
def REVEALED : ℕ := child.k - child.j
/-- `n_sig = m s + j`: 129-bit values of one child signature. -/
def CHILD_VALUES : ℕ := REVEALED * child.s + child.j

theorem codewords_eq : CODEWORDS = Nat.choose 7 2 * 20176 * 528 ^ 2 := by decide
theorem codewords_fit : CODEWORDS ≤ 2 ^ RANK_BITS ∧ 2 ^ (RANK_BITS - 1) < CODEWORDS := by decide
theorem child_values_eq : CHILD_VALUES = 11 ∧ REVEALED = 2 := by decide

/-- The security analysis needs `k ≥ 2`, `s ≥ 2`, at least one revealed group and `d_g > 0`
(`big/SECURITY.md` 3, 4 step 3). -/
theorem child_security_side :
    2 ≤ child.k ∧ 2 ≤ child.s ∧ 1 ≤ REVEALED ∧ 0 < child.dg := by decide

/-! ### Message digest -/

/-- `gb`: width of the gate field. -/
def GATE_BITS : ℕ := 32
/-- `tau`: a digest is admissible only if its gate field is below this. -/
def GATE_THRESHOLD : ℕ := 119008
/-- `b_D`: bits of the transmitted digest counter. -/
def DIGEST_COUNTER_BITS : ℕ := 25

/-- Bit offset of the child index of tree `t` in the digest. -/
def childIndexOffset (t : ℕ) : ℕ := HYPERTREE_BITS + GATE_BITS + t * (FOREST_HEIGHT + RANK_BITS)
/-- Bit offset of the rank of tree `t` in the digest. -/
def rankOffset (t : ℕ) : ℕ := childIndexOffset t + FOREST_HEIGHT

theorem digest_width : childIndexOffset FOREST_TREES = 247 ∧ 247 ≤ 256 := by decide
theorem digest_offsets :
    (List.range FOREST_TREES).map childIndexOffset = [71, 115, 159, 203] ∧
      (List.range FOREST_TREES).map rankOffset = [78, 122, 166, 210] := by decide

/-! ### Signature layout (`big/SPEC.md` 9.2) -/

/-- 16-byte slots: the randomizer, the forest values and paths, the layer values and paths. -/
def SLOTS : ℕ :=
  1 + FOREST_TREES * (CHILD_VALUES + FOREST_HEIGHT) + ∑ i : Fin LAYERS, ((layer i).chains + (layer i).height)

/-- Bits of the tail that carry information: counters and the extra bits of the 129-bit values. -/
def TAIL_BITS : ℕ :=
  DIGEST_COUNTER_BITS + (∑ i : Fin LAYERS, (layer i).counterBits) + FOREST_TREES * CHILD_VALUES +
    ∑ i : Fin LAYERS, (layer i).chains

/-- `S`. -/
def SIGNATURE_BYTES : ℕ := 3312

theorem slots_eq : SLOTS = 205 := by decide
theorem tail_bits_eq : TAIL_BITS = 254 := by decide
/-- `S = 8 * ceil((16 slots + ceil(tail_bits / 8)) / 8)`; two padding bits. -/
theorem signature_bytes_eq :
    SIGNATURE_BYTES = 8 * ((16 * SLOTS + (TAIL_BITS + 7) / 8 + 7) / 8) ∧
      8 * SIGNATURE_BYTES = 128 * SLOTS + TAIL_BITS + 2 := by decide

/-- Byte offset of the part of forest tree `t`. -/
def forestOffset (t : ℕ) : ℕ := 16 + 16 * (CHILD_VALUES + FOREST_HEIGHT) * t
/-- Byte offset of the part of layer `i`. -/
def layerOffset : Fin LAYERS → ℕ := ![1168, 1696, 2224, 2752]
/-- Byte offset of the bit-packed tail. -/
def TAIL_OFFSET : ℕ := 3280

theorem layout_consistent :
    forestOffset FOREST_TREES = layerOffset 0 ∧
      (∀ i : Fin 3, layerOffset i.castSucc + 16 * ((layer i.castSucc).chains + (layer i.castSucc).height) =
        layerOffset i.succ) ∧
      layerOffset 3 + 16 * ((layer 3).chains + (layer 3).height) = TAIL_OFFSET ∧
      TAIL_OFFSET + 32 = SIGNATURE_BYTES := by decide

/-! ### Retry loops -/

/-- Tries of the message-digest search: counters `0 .. 2^25 - 1`. -/
def DIGEST_CUTOFF : ℕ := 2 ^ DIGEST_COUNTER_BITS
/-- Tries of a layer-digest search: counters `0 .. 2^23 - 1`. -/
def LAYER_CUTOFF : ℕ := 2 ^ 23

theorem layer_cutoff_eq (i : Fin LAYERS) : LAYER_CUTOFF = 2 ^ (layer i).counterBits := by
  revert i; decide

/-- Exact-sum codewords of layers 0-2: the number of 23-tuples in `[0, 36]` with sum 414. -/
def LOWER_CODEWORDS : ℕ := 9065220417530417572237510271445097
/-- Exact-sum codewords of layer 3: the number of 24-tuples in `[0, 30]` with sum 360. -/
def TOP_CODEWORDS : ℕ := 5613104279714112414828576903980431

/-- Codewords of layer `i`. -/
def layerCodewords : Fin LAYERS → ℕ := ![LOWER_CODEWORDS, LOWER_CODEWORDS, LOWER_CODEWORDS, TOP_CODEWORDS]

/-- Acceptance probability of one layer-digest try is `layerCodewords i / 2^128`; between `2^-16` and `2^-15`. -/
theorem layer_codewords_range (i : Fin LAYERS) :
    2 ^ 112 ≤ layerCodewords i ∧ layerCodewords i < 2 ^ 113 := by
  revert i; decide

/-- Numerator of the admissible probability `g = tau * |C|^4 / 2^(32 + 4 * 37)`. -/
def ADMISSIBLE_NUM : ℕ := GATE_THRESHOLD * CODEWORDS ^ FOREST_TREES
/-- Its denominator, `2^180`. -/
def ADMISSIBLE_DEN : ℕ := 2 ^ (GATE_BITS + FOREST_TREES * RANK_BITS)

/-- `2^-17 < g < 2^-16` (exactly `2^-16.0135`). -/
theorem admissible_range :
    ADMISSIBLE_DEN < 2 ^ 17 * ADMISSIBLE_NUM ∧ 2 ^ 16 * ADMISSIBLE_NUM < ADMISSIBLE_DEN := by decide

/-! ### Resource counts (`big/SPEC.md` section 11), calls and compressions -/

/-- Calls to build one one-time key: `l` chain starts, `l (w - 1)` steps, one public-key compression. -/
def keyCalls (L : Layer) : ℕ := L.chains + L.chains * (L.radix - 1) + 1
/-- Compressions of the same. -/
def keyBlocks (L : Layer) : ℕ := L.chains + L.chains * (L.radix - 1) + opkBlocks L
/-- Calls to build one tree: `2^h` keys and `2^h - 1` nodes. -/
def treeCalls (L : Layer) : ℕ := 2 ^ L.height * keyCalls L + (2 ^ L.height - 1)
/-- Compressions of the same. -/
def treeBlocks (L : Layer) : ℕ := 2 ^ L.height * keyBlocks L + (2 ^ L.height - 1)

/-- Blocks of the child public-key compression (FPK): `ceil((8 + 16 k + ceil(k / 8)) / 64)`. -/
def fpkBlocks : ℕ := (8 + 16 * child.k + (child.k + 7) / 8 + 63) / 64
/-- Blocks of the group compression (FGRP). -/
def fgrpBlocks : ℕ := (8 + 16 * child.s + (child.s + 7) / 8 + 63) / 64
/-- Blocks of the few-time public-key compression (FROOT). -/
def frootBlocks : ℕ := (8 + 16 * FOREST_TREES + 63) / 64

theorem few_time_blocks : fpkBlocks = 2 ∧ fgrpBlocks = 1 ∧ frootBlocks = 2 := by decide

/-- Calls to build one child: `k s` starts, `k s (w - 1)` steps, `k` group compressions,
`k (w2 - 1)` group-chain steps, one public-key compression. -/
def childCalls : ℕ :=
  child.k * child.s + child.k * child.s * (child.w - 1) + child.k + child.k * (child.w2 - 1) + 1
/-- Compressions of the same. -/
def childBlocks : ℕ :=
  child.k * child.s + child.k * child.s * (child.w - 1) + child.k * fgrpBlocks +
    child.k * (child.w2 - 1) + fpkBlocks
/-- Calls to build the forest of one instance. -/
def forestCalls : ℕ := FOREST_TREES * CHILDREN * childCalls + FOREST_TREES * (CHILDREN - 1) + 1
/-- Compressions of the same. -/
def forestBlocks : ℕ :=
  FOREST_TREES * CHILDREN * childBlocks + FOREST_TREES * (CHILDREN - 1) + frootBlocks

/-- Key generation: calls. -/
def KEYGEN_CALLS : ℕ := 381951
/-- Key generation: compressions, the same for every secret key and oracle. -/
def KEYGEN_BLOCKS : ℕ := 385023
/-- Signing without the search tries: calls. -/
def SIGN_FIXED_CALLS : ℕ := 3404794
/-- Signing without the search tries: compressions. One more compression per try. -/
def SIGN_FIXED_BLOCKS : ℕ := 3423740
/-- Verification on an input that passes every structural test: calls. -/
def VERIFY_CALLS : ℕ := 2159
/-- Verification: compressions on an input that passes every test, and the bound on every input. -/
def VERIFY_BLOCKS : ℕ := 2185

theorem keygen_counts : treeCalls topLayer = KEYGEN_CALLS ∧ treeBlocks topLayer = KEYGEN_BLOCKS := by
  decide

/-- Randomizer (one call, two blocks), forest, the three lower trees, the top tree. -/
theorem sign_fixed_counts :
    1 + forestCalls + ∑ i : Fin LAYERS, treeCalls (layer i) = SIGN_FIXED_CALLS ∧
      2 + forestBlocks + ∑ i : Fin LAYERS, treeBlocks (layer i) = SIGN_FIXED_BLOCKS := by decide

theorem sign_components :
    forestBlocks = 402942 ∧ treeBlocks lowerLayer = 878591 ∧ childBlocks = 786 ∧
      keyBlocks lowerLayer = 857 ∧ keyBlocks topLayer = 751 := by decide

/-- Verifier's calls for one forest tree: the revealed groups (`d_g` steps, the group compression and the
whole group chain each), the hidden groups (`d_h` steps in total), the child public key, the path. -/
def verifyTreeCalls : ℕ :=
  REVEALED * (child.dg + 1 + (child.w2 - 1)) + child.dh + 1 + FOREST_HEIGHT
/-- Verifier's calls for one layer: the layer digest, `V` steps, the public key, the path. -/
def verifyLayerCalls (L : Layer) : ℕ := 1 + L.digitSum + 1 + L.height

theorem verify_counts :
    1 + FOREST_TREES * verifyTreeCalls + 1 + ∑ i : Fin LAYERS, verifyLayerCalls (layer i) = VERIFY_CALLS ∧
      1 + FOREST_TREES * (verifyTreeCalls + (fpkBlocks - 1)) + frootBlocks +
        ∑ i : Fin LAYERS, (verifyLayerCalls (layer i) + (opkBlocks (layer i) - 1)) = VERIFY_BLOCKS := by
  decide

/-- Compressions spent before each rejection point (`big/SPEC.md` section 10): padding, digest, the four
layer digests. -/
theorem verify_rejection_points :
    1 + FOREST_TREES * (verifyTreeCalls + (fpkBlocks - 1)) + frootBlocks + 1 = 516 ∧
      516 + (verifyLayerCalls lowerLayer + (opkBlocks lowerLayer - 1)) = 947 ∧
      947 + (verifyLayerCalls lowerLayer + (opkBlocks lowerLayer - 1)) = 1378 ∧
      1378 + (verifyLayerCalls lowerLayer + (opkBlocks lowerLayer - 1)) = 1809 := by decide

/-! ### The claim -/

/-- `C`: the claimed bound on verification cycles, stated at the cap `200 S` as the reference does. -/
def CYCLE_CLAIM : ℕ := 662400

theorem cycle_claim_eq : CYCLE_CLAIM = SIGNATURE_BYTES * 200 := by decide

/-- The universal verification compression ceiling, `5024 N ≤ 4121 S`, holds with 531 to spare. -/
theorem verify_blocks_fit : 5024 * VERIFY_BLOCKS ≤ 4121 * SIGNATURE_BYTES ∧
    5024 * (VERIFY_BLOCKS + 531) ≤ 4121 * SIGNATURE_BYTES ∧
    4121 * SIGNATURE_BYTES < 5024 * (VERIFY_BLOCKS + 532) := by decide

theorem keygen_blocks_fit : KEYGEN_BLOCKS + 10240 = 395263 := by decide

/-- Worst-case signing compressions: every search at its cutoff. -/
theorem sign_worst_case :
    SIGN_FIXED_BLOCKS + DIGEST_CUTOFF + LAYERS * LAYER_CUTOFF = 70532604 := by decide


/-! ### Per-class counts of `big/SPEC.md` section 11 (calls) -/

/-- Chain steps of one one-time key: `sum_c (w - 1)`. -/
def keySteps (L : Layer) : ℕ := L.chains * (L.radix - 1)

/-- Keygen: one top tree. OSEED, OSTEP, OPK calls, OPK blocks, ONODE. -/
theorem keygen_class_counts :
    2 ^ topLayer.height * topLayer.chains = 12288 ∧
      2 ^ topLayer.height * keySteps topLayer = 368640 ∧
      2 ^ topLayer.height = 512 ∧ 2 ^ topLayer.height * opkBlocks topLayer = 3584 ∧
      2 ^ topLayer.height - 1 = 511 := by decide

/-- Signing, fixed part: OSEED, OSTEP, OPK calls / blocks, ONODE over the four trees. -/
theorem sign_layer_class_counts :
    (∑ i : Fin LAYERS, 2 ^ (layer i).height * (layer i).chains) = 82944 ∧
      (∑ i : Fin LAYERS, 2 ^ (layer i).height * keySteps (layer i)) = 2912256 ∧
      (∑ i : Fin LAYERS, 2 ^ (layer i).height) = 3584 ∧
      (∑ i : Fin LAYERS, 2 ^ (layer i).height * opkBlocks (layer i)) = 22016 ∧
      (∑ i : Fin LAYERS, (2 ^ (layer i).height - 1)) = 3580 := by decide

/-- Signing, fixed part: FSEED, FSTEP, FGRP, FGSTEP, FPK calls / blocks, FNODE over the forest. -/
theorem sign_forest_class_counts :
    FOREST_TREES * CHILDREN * (child.k * child.s) = 10752 ∧
      FOREST_TREES * CHILDREN * (child.k * child.s * (child.w - 1)) = 333312 ∧
      FOREST_TREES * CHILDREN * child.k = 3584 ∧
      FOREST_TREES * CHILDREN * (child.k * (child.w2 - 1)) = 53760 ∧
      FOREST_TREES * CHILDREN = 512 ∧ FOREST_TREES * CHILDREN * fpkBlocks = 1024 ∧
      FOREST_TREES * (CHILDREN - 1) = 508 := by decide

/-- Verification, full path: OSTEP, OPK calls / blocks, ONODE, FSTEP, FGRP, FGSTEP, FPK, FNODE. -/
theorem verify_class_counts :
    (∑ i : Fin LAYERS, (layer i).digitSum) = 1602 ∧
      (∑ i : Fin LAYERS, opkBlocks (layer i)) = 25 ∧
      (∑ i : Fin LAYERS, (layer i).height) = 39 ∧
      FOREST_TREES * (REVEALED * child.dg) = 248 ∧
      FOREST_TREES * REVEALED = 8 ∧
      FOREST_TREES * (REVEALED * (child.w2 - 1) + child.dh) = 220 ∧
      FOREST_TREES * fpkBlocks = 8 ∧ FOREST_TREES * FOREST_HEIGHT = 28 := by decide

/-! ### Frozen tail bits of `big/SPEC.md` 9.2 -/

/-- Tail bit of the counter of layer `i`. -/
def layerCounterBit (i : ℕ) : ℕ := DIGEST_COUNTER_BITS + 23 * i
/-- First tail bit of the extra bits of the forest values. -/
def FOREST_EXTRA_BIT : ℕ := DIGEST_COUNTER_BITS + ∑ i : Fin LAYERS, (layer i).counterBits
/-- First tail bit of the extra bits of the one-time signatures. -/
def LAYER_EXTRA_BIT : ℕ := FOREST_EXTRA_BIT + FOREST_TREES * CHILD_VALUES

theorem tail_bit_offsets :
    (List.range LAYERS).map layerCounterBit = [25, 48, 71, 94] ∧ FOREST_EXTRA_BIT = 117 ∧
      LAYER_EXTRA_BIT = 161 ∧ LAYER_EXTRA_BIT + 3 * lowerLayer.chains = 230 ∧
      230 + topLayer.chains = TAIL_BITS ∧ TAIL_BITS + 2 = 256 := by decide

/-- Information bits: `128 + 128 * 204 + 117 + 137 = 26,494`, `S = ceil(26,494 / 8)`. -/
theorem information_bits :
    128 * SLOTS + TAIL_BITS = 26494 ∧ SIGNATURE_BYTES = (26494 + 7) / 8 := by decide

end ShrincsGolfCandidate.BigRung.Spec
