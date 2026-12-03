import ShrincsGolfCandidate.ShrincsKeygenEncoding
import ShrincsGolfCandidate.ShrincsForsPairEncoding

/-! Typed addresses for every layer and tree in the submitted programs. -/
namespace ShrincsGolfCandidate.ShrincsBoundedAddress
open ShrincsGolfCandidate ShrincsRawOracle ShrincsInputEncoding
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def address (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 17) : SLHDSA.Adrs :=
  ⟨layer.toNat, tree.toNat, kind.toNat, leaf.toNat, field.toNat, counter.toNat⟩

theorem address_fits (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 17) :
    CompactFits (address layer tree kind leaf field counter) := by
  have hh := layer.isLt
  have ht := tree.isLt
  have hk := kind.isLt
  have hl := leaf.isLt
  have hf := field.isLt
  have hc := counter.isLt
  simp only [CompactFits, address]
  omega

def addressBits (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 17) : LegacyGolf.Bytes 10 :=
  (counter ++ (field ++ (leaf ++ (kind ++ (tree ++ layer))))).setWidth 80

theorem compact_address (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 17) :
    compactAddress (addressBytes (address layer tree kind leaf field counter)) =
      addressBits layer tree kind leaf field counter := by
  obtain ⟨hl, ht, hy, h1, h2, h3⟩ := address_fits layer tree kind leaf field counter
  have hd : SLHDSA.Adrs.fromCompressedSha2
      (addressBytes (address layer tree kind leaf field counter)).toList =
        address layer tree kind leaf field counter := by
    simpa [addressBytes] using SLHDSA.Adrs.fromCompressedSha2_compressSha2
      (address layer tree kind leaf field counter)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
  rw [compactAddress, hd]
  simp only [address, addressBits, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases h1 : j < 57
  · simp [h1]
  · by_cases h2 : j - 57 < 17
    · simp [h1, h2, show j - 57 < 19 by omega]
    · have hfalse : counter.getLsbD (j - 57) = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le counter.isLt
            (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 17 ≤ j - 57 by omega)))]
        rfl
      simp [h1, hfalse]

theorem leaf_request (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 17) (value : LegacyGolf.Bytes 16) :
    request (.publicHash (.thash ShrincsMachine.publicSeed
      (addressBytes (address layer tree kind leaf field counter)) [ShrincsBytes.unpack value])) =
      ShrincsOracleWire.encode (n := 42) 0
        (value ++ addressBits layer tree kind leaf field counter ++
          0x2f2e2d2c2b2a29282726252423222120#128) := by
  rw [ShrincsForsLeafEncoding.single_leaf_request _ (address_fits _ _ _ _ _ _), compact_address]

theorem pair_request (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 17)
    (left right : LegacyGolf.Bytes 16) :
    request (.publicHash (.thash ShrincsMachine.publicSeed
      (addressBytes (address layer tree kind leaf field counter))
      [ShrincsBytes.unpack left, ShrincsBytes.unpack right])) =
      ShrincsOracleWire.encode (n := 58) 0
        ((right ++ left) ++ addressBits layer tree kind leaf field counter ++
          0x2f2e2d2c2b2a29282726252423222120#128) := by
  rw [ShrincsForsPairEncoding.pair_request _ (address_fits _ _ _ _ _ _), compact_address]

theorem wots_address_key (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (step : BitVec 17) :
    ShrincsSha2.primitives.core.adrsToKey (address layer tree 0 leaf chain step) =
      addressBytes (address layer tree 0 leaf chain step) := by
  have hl := layer.isLt
  have ht := tree.isLt
  have hk := leaf.isLt
  have hc := chain.isLt
  have hs := step.isLt
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · simp [address, SLHDSA.Adrs.isCanonical, SLHDSA.Adrs.Fits, SLHDSA.AddrType.ofCode]
    omega
  all_goals
    simp only [address, SLHDSA.Adrs.Fits]
    norm_num
    omega

def address19 (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 19) : SLHDSA.Adrs :=
  ⟨layer.toNat, tree.toNat, kind.toNat, leaf.toNat, field.toNat, counter.toNat⟩

theorem address19_fits (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 19) :
    CompactFits (address19 layer tree kind leaf field counter) := by
  have hh := layer.isLt
  have ht := tree.isLt
  have hk := kind.isLt
  have hl := leaf.isLt
  have hf := field.isLt
  have hc := counter.isLt
  simp only [CompactFits, address19]
  omega

def addressBits19 (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 19) : LegacyGolf.Bytes 10 :=
  (counter ++ (field ++ (leaf ++ (kind ++ (tree ++ layer))))).setWidth 80

theorem compact_address19 (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 19) :
    compactAddress (addressBytes (address19 layer tree kind leaf field counter)) =
      addressBits19 layer tree kind leaf field counter := by
  obtain ⟨hl, ht, hy, h1, h2, h3⟩ := address19_fits layer tree kind leaf field counter
  have hd : SLHDSA.Adrs.fromCompressedSha2
      (addressBytes (address19 layer tree kind leaf field counter)).toList =
        address19 layer tree kind leaf field counter := by
    simpa [addressBytes] using SLHDSA.Adrs.fromCompressedSha2_compressSha2
      (address19 layer tree kind leaf field counter)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
  rw [compactAddress, hd]
  simp only [address19, addressBits19, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem leaf_request19 (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 19) (value : LegacyGolf.Bytes 16) :
    request (.publicHash (.thash ShrincsMachine.publicSeed
      (addressBytes (address19 layer tree kind leaf field counter)) [ShrincsBytes.unpack value])) =
      ShrincsOracleWire.encode (n := 42) 0
        (value ++ addressBits19 layer tree kind leaf field counter ++
          0x2f2e2d2c2b2a29282726252423222120#128) := by
  rw [ShrincsForsLeafEncoding.single_leaf_request _ (address19_fits _ _ _ _ _ _), compact_address19]

theorem pair_request19 (layer : BitVec 3) (tree : BitVec 36) (kind : BitVec 3)
    (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 19)
    (left right : LegacyGolf.Bytes 16) :
    request (.publicHash (.thash ShrincsMachine.publicSeed
      (addressBytes (address19 layer tree kind leaf field counter))
      [ShrincsBytes.unpack left, ShrincsBytes.unpack right])) =
      ShrincsOracleWire.encode (n := 58) 0
        ((right ++ left) ++ addressBits19 layer tree kind leaf field counter ++
          0x2f2e2d2c2b2a29282726252423222120#128) := by
  rw [ShrincsForsPairEncoding.pair_request _ (address19_fits _ _ _ _ _ _), compact_address19]

end ShrincsGolfCandidate.ShrincsBoundedAddress
#print axioms ShrincsGolfCandidate.ShrincsBoundedAddress.pair_request
#print axioms ShrincsGolfCandidate.ShrincsBoundedAddress.wots_address_key
