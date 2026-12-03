import ShrincsGolfCandidate.ShrincsVerifyDigest

/-! # Functional and machine digest positions

The machine's tree and leaf words agree with the functional parser for every
184-bit H_msg digest, including all values of the discarded padding bits.
-/
namespace ShrincsGolfCandidate.ShrincsDigestPosition
open ShrincsVerifyDigest
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem tree_formula (a : BitVec 184) :
    (SLHDSA.splitDigest ShrincsSha2.params (ShrincsBytes.unpack a)).idxTree.val =
      (((((a.extractLsb' 128 8).toNat * 256 + (a.extractLsb' 136 8).toNat) * 256 +
        (a.extractLsb' 144 8).toNat) * 256 + (a.extractLsb' 152 8).toNat) * 256 +
        (a.extractLsb' 160 8).toNat) % 2^36 := by
  simp only [SLHDSA.splitDigest, SLHDSA.digestTreeBytes_toList]
  norm_num only [ShrincsSha2.params, SLHDSA.Params.treeIdxBytes,
    SLHDSA.Params.digestBytes, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub]
  have hbytes : ((ShrincsBytes.unpack (n := 23) a).toList.drop 16).take 5 =
      [UInt8.ofBitVec (a.extractLsb' 128 8), UInt8.ofBitVec (a.extractLsb' 136 8),
       UInt8.ofBitVec (a.extractLsb' 144 8), UInt8.ofBitVec (a.extractLsb' 152 8),
       UInt8.ofBitVec (a.extractLsb' 160 8)] := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp at hi
      interval_cases i <;> simp [ShrincsBytes.unpack]
  rw [hbytes]
  simp [SLHDSA.toInt]

theorem append_nat {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2^n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem extract_extract {w start outer len inner : Nat} (x : BitVec w)
    (h : inner + len ≤ outer) :
    (x.extractLsb' start outer).extractLsb' inner len =
      x.extractLsb' (start + inner) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show inner + i < outer by omega, Nat.add_assoc]

theorem treeWord_extract184 (answer : BitVec 256) :
    treeWord ((answer.extractLsb' 0 184).extractLsb' 128 64) =
      treeWord (answer.extractLsb' 128 64) := by
  unfold treeWord
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem leafWord_extract184 (answer : BitVec 256) :
    leafWord ((answer.extractLsb' 0 184).extractLsb' 128 64) =
      leafWord (answer.extractLsb' 128 64) := by
  unfold leafWord
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem tree_spec (a : BitVec 184) :
    (SLHDSA.splitDigest ShrincsSha2.params (ShrincsBytes.unpack a)).idxTree.val =
      (treeWord (a.extractLsb' 128 64)).toNat := by
  rw [tree_formula]
  simp (disch := decide) only [treeWord, BitVec.toNat_setWidth_of_le,
    BitVec.toNat_setWidth, append_nat, extract_extract]
  norm_num only [Nat.reduceAdd, Nat.reducePow]

theorem leaf_formula (a : BitVec 184) :
    (SLHDSA.splitDigest ShrincsSha2.params (ShrincsBytes.unpack a)).idxLeaf.val =
      ((a.extractLsb' 168 8).toNat * 256 + (a.extractLsb' 176 8).toNat) % 2^9 := by
  simp only [SLHDSA.splitDigest, SLHDSA.digestLeafBytes_toList]
  norm_num only [ShrincsSha2.params, SLHDSA.Params.treeIdxBytes,
    SLHDSA.Params.digestBytes, SLHDSA.Params.leafIdxBytes,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub]
  have hbytes : ((ShrincsBytes.unpack (n := 23) a).toList.drop 21).take 2 =
      [UInt8.ofBitVec (a.extractLsb' 168 8), UInt8.ofBitVec (a.extractLsb' 176 8)] := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp at hi
      interval_cases i <;> simp [ShrincsBytes.unpack]
  rw [hbytes]
  simp [SLHDSA.toInt]

theorem leaf_spec (a : BitVec 184) :
    (SLHDSA.splitDigest ShrincsSha2.params (ShrincsBytes.unpack a)).idxLeaf.val =
      (leafWord (a.extractLsb' 128 64)).toNat := by
  rw [leaf_formula]
  simp (disch := decide) only [leafWord, BitVec.toNat_setWidth_of_le,
    BitVec.toNat_setWidth, append_nat, extract_extract]
  norm_num only [Nat.reduceAdd, Nat.reducePow]

/-- Positions recovered from the actual HASH response agree with the functional
H_msg answer (the first 23 response bytes). The final nine response bytes may
have any value. -/
theorem positions_after (s : RiscvZkvm.Rv64.MachineState) (answer : BitVec 256) :
    ((decodeDigest.res.toState (afterDigest s answer)).getReg .x8).toNat =
      (SLHDSA.splitDigest ShrincsSha2.params
        (ShrincsBytes.unpack (answer.extractLsb' 0 184))).idxTree.val ∧
    ((decodeDigest.res.toState (afterDigest s answer)).getReg .x9).toNat =
      (SLHDSA.splitDigest ShrincsSha2.params
        (ShrincsBytes.unpack (answer.extractLsb' 0 184))).idxLeaf.val := by
  constructor
  · rw [tree_result, after_word, tree_spec, treeWord_extract184]
  · rw [leaf_result, after_word, leaf_spec, leafWord_extract184]

end ShrincsGolfCandidate.ShrincsDigestPosition

#print axioms ShrincsGolfCandidate.ShrincsDigestPosition.positions_after
