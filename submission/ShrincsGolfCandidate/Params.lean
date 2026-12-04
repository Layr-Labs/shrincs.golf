import ShrincsGolf
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Parameters and Encodings for S = 4414 Stateless Hash-Based Signatures

Design:
- 5-layer hypertree of total height h = 43: layers 0..3 have height 9, top layer 4 has height 7.
- Uniform mixed-radix WOTS+C across all 5 layers: l = 21 chains (2 x 7-bit + 19 x 6-bit = 128 bits),
  fixed target digit sum 830 (so worst-case verify chain work is identically 1451 - 830 = 621 hashes),
  2-byte counter wctr in [0, 65536).
- FORS with k = 9 trees of height a = 13, paired with 17-bit PoW grinding on 4-byte counter g_ctr.
- 2-seeds-per-compression secret derivation using the full 256-bit output of H.
- Total signature size S = 4414 bytes:
    [0..16)      R (16B)
    [16..2032)   FORS: 9 * (1 + 13) * 16 = 2016B
    [2032..4400) HT: 5 * 21 * 16 + 43 * 16 = 2368B
    [4400..4404) g_ctr (4B)
    [4404..4414) wctr[0..4] (5 * 2B = 10B)
-/

namespace ShrincsGolfCandidate.Params

open ShrincsGolf

def SIG_BYTES : Nat := 4414
def HT_LAYERS : Nat := 5
def HT_HEIGHT : Nat := 43
def WOTS_LEN : Nat := 21
def WOTS_TARGET : Nat := 830
def WOTS_MAX_SUM : Nat := 1451
def WOTS_VERIFY_STEPS : Nat := 621
def WOTS_MAX_CTR : Nat := 65536
def FORS_TREES : Nat := 9
def FORS_HEIGHT : Nat := 13
def POW_BITS : Nat := 17
def POW_MAX_CTR : Nat := 35201024

def sizes : Sizes := ⟨SIG_BYTES⟩

def layout : Layout :=
  { message := 0, secretKey := 32, publicKey := 64, signature := 80 }

def layerHp (layer : Nat) : Nat :=
  if layer = 4 then 7 else 9

def layerTree (pos layer : Nat) : Nat :=
  if layer < 4 then pos >>> (9 * (layer + 1)) else 0

def layerLeaf (pos layer : Nat) : Nat :=
  if layer < 4 then (pos >>> (9 * layer)) % 512 else (pos >>> 36) % 128

theorem layerTree_lt {pos layer : Nat} (hpos : pos < 2 ^ 43) (hl : layer < 5) :
    layerTree pos layer < 2 ^ (43 - 9 * (layer + 1)) := by
  unfold layerTree
  split_ifs with h
  · rw [Nat.shiftRight_eq_div_pow]
    have h43 : 43 = 9 * (layer + 1) + (43 - 9 * (layer + 1)) := by omega
    rw [h43, Nat.pow_add] at hpos
    exact Nat.div_lt_of_lt_mul hpos
  · simp

theorem layerLeaf_lt (pos layer : Nat) :
    layerLeaf pos layer < 2 ^ layerHp layer := by
  unfold layerLeaf layerHp
  split_ifs <;> omega

theorem layerTree_zero_top (pos : Nat) : layerTree pos 4 = 0 := by
  simp [layerTree]

theorem layer_pos_step {pos layer : Nat} (hpos : pos < 2 ^ 43) (hl : layer < 4) :
    layerTree pos layer =
      layerTree pos (layer + 1) * 2 ^ layerHp (layer + 1) + layerLeaf pos (layer + 1) := by
  unfold layerTree layerLeaf layerHp
  by_cases h3 : layer = 3
  · subst h3
    simp only [Nat.reduceAdd, lt_self_iff_false, ↓reduceIte, Nat.zero_mul, Nat.zero_add,
      Nat.reduceLT, Nat.reduceMul]
    rw [Nat.shiftRight_eq_div_pow]
    have hdiv : pos / 2 ^ 36 < 128 := by omega
    exact (Nat.mod_eq_of_lt hdiv).symm
  · have hl1 : layer + 1 < 4 := by omega
    have hne : layer + 1 ≠ 4 := by omega
    simp only [hl, hl1, hne, ↓reduceIte]
    simp only [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (9 * (layer + 1 + 1)) = 2 ^ (9 * (layer + 1)) * 2 ^ 9 := by
      rw [← Nat.pow_add, show 9 * (layer + 1 + 1) = 9 * (layer + 1) + 9 by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have h := (Nat.div_add_mod (pos / 2 ^ (9 * (layer + 1))) (2 ^ 9)).symm
    simpa [Nat.mul_comm] using h

/-! ### 128-bit nodes and 64-bit word splitting -/

abbrev Node := BitVec 128
abbrev U64 := BitVec 64

def nodeLo (x : Node) : U64 := x.extractLsb' 0 64
def nodeHi (x : Node) : U64 := x.extractLsb' 64 64

def mkNode (lo hi : U64) : Node :=
  hi ++ lo

theorem nodeLo_mkNode (lo hi : U64) : nodeLo (mkNode lo hi) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [nodeLo, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi',
    decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

theorem nodeHi_mkNode (lo hi : U64) : nodeHi (mkNode lo hi) = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have hge : ¬ (64 + i < 64) := by omega
  have hsub : 64 + i - 64 = i := by omega
  simp only [nodeHi, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi',
    decide_true, Bool.true_and, hge, ↓reduceIte, hsub]

theorem mkNode_eta (x : Node) : mkNode (nodeLo x) (nodeHi x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [mkNode, nodeLo, nodeHi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split_ifs with h
  · simp [h]
  · have hlt : i - 64 < 64 := by omega
    have hadd : 64 + (i - 64) = i := by omega
    simp [hlt, hadd]

def hashLoNode (h : BitVec 256) : Node := h.extractLsb' 0 128
def hashHiNode (h : BitVec 256) : Node := h.extractLsb' 128 128

def wordOf256 (h : BitVec 256) (i : Nat) : U64 := h.extractLsb' (64 * i) 64

/-! ### WOTS+C mixed-radix digits: 2 x 7-bit + 19 x 6-bit = 128 bits -/

def wotsWidth (j : Nat) : Nat := if j < 2 then 7 else 6
def wotsMaxDigit (j : Nat) : Nat := if j < 2 then 127 else 63
def wotsBitOffset (j : Nat) : Nat := if j < 2 then 7 * j else 14 + 6 * (j - 2)

def wotsDigit (d : Node) (j : Nat) : Nat :=
  (d.toNat >>> wotsBitOffset j) % 2 ^ wotsWidth j

def wotsDigitSum (d : Node) : Nat :=
  ∑ j ∈ Finset.range WOTS_LEN, wotsDigit d j

theorem wotsDigit_le (d : Node) (j : Nat) : wotsDigit d j ≤ wotsMaxDigit j := by
  unfold wotsDigit wotsMaxDigit wotsWidth
  split_ifs <;> omega

theorem wotsMaxDigit_sum :
    (∑ j ∈ Finset.range WOTS_LEN, wotsMaxDigit j) = WOTS_MAX_SUM := by
  simp [WOTS_LEN, WOTS_MAX_SUM, Finset.sum_range_succ, wotsMaxDigit]

theorem wotsVerifySteps_sum {d : Node} (hsum : wotsDigitSum d = WOTS_TARGET) :
    (∑ j ∈ Finset.range WOTS_LEN, (wotsMaxDigit j - wotsDigit d j)) = WOTS_VERIFY_STEPS := by
  have hle : ∀ j ∈ Finset.range WOTS_LEN, wotsDigit d j ≤ wotsMaxDigit j :=
    fun j _ => wotsDigit_le d j
  have hsub := Finset.sum_tsub_distrib (Finset.range WOTS_LEN) hle
  rw [hsub, wotsMaxDigit_sum]
  change WOTS_MAX_SUM - wotsDigitSum d = WOTS_VERIFY_STEPS
  rw [hsum]
  rfl

/-- Reconstruction of a 128-bit node from its 21 WOTS+C digits. -/
theorem wotsDigits_inj {d₁ d₂ : Node}
    (h : ∀ j < WOTS_LEN, wotsDigit d₁ j = wotsDigit d₂ j) : d₁ = d₂ := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 128
  · -- Find which digit j covers bit i
    by_cases h14 : i < 14
    · let j := i / 7
      have hj : j < 2 := by omega
      have hj21 : j < WOTS_LEN := by dsimp [WOTS_LEN]; omega
      have hdj := h j hj21
      unfold wotsDigit wotsBitOffset wotsWidth at hdj
      simp only [hj, ↓reduceIte] at hdj
      have hbit := congrArg (fun n => n.testBit (i % 7)) hdj
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hbit
      have hlt7 : i % 7 < 7 := by omega
      have hadd : 7 * j + i % 7 = i := by omega
      simpa [hlt7, hadd] using hbit
    · let j := 2 + (i - 14) / 6
      have hj2 : ¬ j < 2 := by omega
      have hj21 : j < WOTS_LEN := by dsimp [WOTS_LEN]; omega
      have hdj := h j hj21
      unfold wotsDigit wotsBitOffset wotsWidth at hdj
      simp only [hj2, ↓reduceIte] at hdj
      have hbit := congrArg (fun n => n.testBit ((i - 14) % 6)) hdj
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hbit
      have hlt6 : (i - 14) % 6 < 6 := by omega
      have hadd : 14 + 6 * (j - 2) + (i - 14) % 6 = i := by omega
      simpa [hlt6, hadd] using hbit
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le d₁.isLt (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le d₂.isLt (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Dominance-free property of fixed-sum WOTS+C: two distinct digests with the same sum
must disagree with the forged digit strictly smaller on some chain. -/
theorem wots_dominance_free {d₁ d₂ : Node} (hne : d₁ ≠ d₂)
    (h1 : wotsDigitSum d₁ = WOTS_TARGET) (h2 : wotsDigitSum d₂ = WOTS_TARGET) :
    ∃ j < WOTS_LEN, wotsDigit d₂ j < wotsDigit d₁ j := by
  by_contra hno
  push Not at hno
  have hle : ∀ j ∈ Finset.range WOTS_LEN, wotsDigit d₁ j ≤ wotsDigit d₂ j := by
    intro j hj
    exact hno j (Finset.mem_range.mp hj)
  have heq_all : ∀ j ∈ Finset.range WOTS_LEN, wotsDigit d₁ j = wotsDigit d₂ j := by
    by_contra hdiff
    push Not at hdiff
    obtain ⟨j₀, hj₀, hneq⟩ := hdiff
    have hlt : wotsDigit d₁ j₀ < wotsDigit d₂ j₀ := lt_of_le_of_ne (hle j₀ hj₀) hneq
    have hsum_lt : wotsDigitSum d₁ < wotsDigitSum d₂ :=
      Finset.sum_lt_sum hle ⟨j₀, hj₀, hlt⟩
    omega
  exact hne (wotsDigits_inj fun j hj => heq_all j (Finset.mem_range.mpr hj))

/-! ### Message digest bit-field extraction -/

def powOk (digest : BitVec 256) : Bool :=
  digest.toNat % 2 ^ POW_BITS == 0

def digestPos (digest : BitVec 256) : Nat :=
  (digest.toNat >>> POW_BITS) % 2 ^ HT_HEIGHT

def digestForsIdx (digest : BitVec 256) (t : Nat) : Nat :=
  (digest.toNat >>> (60 + FORS_HEIGHT * t)) % 2 ^ FORS_HEIGHT

theorem digestPos_lt (digest : BitVec 256) : digestPos digest < 2 ^ HT_HEIGHT :=
  Nat.mod_lt _ (by positivity)

theorem digestForsIdx_lt (digest : BitVec 256) (t : Nat) :
    digestForsIdx digest t < 2 ^ FORS_HEIGHT :=
  Nat.mod_lt _ (by positivity)

/-! ### Exact WOTS+C count for target sum 830 via 33-term inclusion-exclusion -/

/-- Exact binomial `Nat.choose n 20` computed directly as `n*(n-1)*...*(n-19) / 20!`. -/
def choose20 (n : Nat) : Nat :=
  let rec go (k acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (acc * (n - k'))
  go 20 1 / 2432902008176640000

/-- Fast `Nat.choose 2 i` and `Nat.choose 19 j` avoiding Pascal recursion in kernel reduction. -/
def choose2 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 1 | _ => 0

def choose19 : Nat → Nat
  | 0 => 1 | 1 => 19 | 2 => 171 | 3 => 969 | 4 => 3876 | 5 => 11628
  | 6 => 27132 | 7 => 50388 | 8 => 75582 | 9 => 92378 | 10 => 92378
  | 11 => 75582 | 12 => 50388 | _ => 0

/-- Pure `Nat` inclusion-exclusion (positive terms for even `i + j`, negative for odd `i + j`). -/
def wotsTargetPos : Nat :=
  (List.range 3).foldl (fun acc i =>
    (List.range 13).foldl (fun acc2 j =>
      if 128 * i + 64 * j ≤ 830 ∧ (i + j) % 2 = 0 then
        acc2 + choose2 i * choose19 j * choose20 (830 - 128 * i - 64 * j + 20)
      else acc2) acc) 0

def wotsTargetNeg : Nat :=
  (List.range 3).foldl (fun acc i =>
    (List.range 13).foldl (fun acc2 j =>
      if 128 * i + 64 * j ≤ 830 ∧ (i + j) % 2 = 1 then
        acc2 + choose2 i * choose19 j * choose20 (830 - 128 * i - 64 * j + 20)
      else acc2) acc) 0

def wotsTargetCount : Nat := wotsTargetPos - wotsTargetNeg

/-- 1 / p_wots <= 431, i.e., 431 * count >= 2^128. -/
theorem wotsTargetCount_ge : 2 ^ 128 ≤ 431 * wotsTargetCount := by
  decide +kernel

/-- Also upper bound for sanity: 430 * count <= 2^128. -/
theorem wotsTargetCount_le : 430 * wotsTargetCount ≤ 2 ^ 128 := by
  decide +kernel

end ShrincsGolfCandidate.Params
