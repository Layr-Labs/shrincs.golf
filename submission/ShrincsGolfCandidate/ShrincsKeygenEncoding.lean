import ShrincsGolfCandidate.ShrincsForsLeafEncoding

/-! Compact key-generation addresses and typed secret-PRF requests. -/
namespace ShrincsGolfCandidate.ShrincsKeygenEncoding
open ShrincsGolfCandidate ShrincsRawOracle ShrincsInputEncoding
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def address (kind : BitVec 3) (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 17) :
    SLHDSA.Adrs := ⟨4, 0, kind.toNat, leaf.toNat, field.toNat, counter.toNat⟩

theorem address_fits (kind : BitVec 3) (leaf : BitVec 9) (field : BitVec 6)
    (counter : BitVec 17) : CompactFits (address kind leaf field counter) := by
  have hk := kind.isLt
  have hl := leaf.isLt
  have hf := field.isLt
  have hc := counter.isLt
  simp only [CompactFits, address]
  omega

def addressBits (kind : BitVec 3) (leaf : BitVec 9) (field : BitVec 6) (counter : BitVec 17) :
    LegacyGolf.Bytes 10 := (counter ++ (field ++ (leaf ++ (kind ++ (0#36 ++ 4#3))))).setWidth 80

theorem compact_address (kind : BitVec 3) (leaf : BitVec 9) (field : BitVec 6)
    (counter : BitVec 17) :
    compactAddress (addressBytes (address kind leaf field counter)) =
      addressBits kind leaf field counter := by
  obtain ⟨hl, ht, hy, h1, h2, h3⟩ := address_fits kind leaf field counter
  have hd : SLHDSA.Adrs.fromCompressedSha2
      (addressBytes (address kind leaf field counter)).toList = address kind leaf field counter := by
    simpa [addressBytes] using SLHDSA.Adrs.fromCompressedSha2_compressSha2
      (address kind leaf field counter)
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

/-- A secret-PRF request contains the same fixed-size payload as a single-node
hash and has its own domain byte. -/
theorem secret_request (adrs : SLHDSA.Adrs) (hfits : CompactFits adrs)
    (secret : LegacyGolf.Bytes 16) :
    request (.prf ShrincsMachine.publicSeed (ShrincsBytes.unpack secret) adrs) =
      ShrincsOracleWire.encode (n := 42) 1
        (secret ++ compactAddress (addressBytes adrs) ++
          0x2f2e2d2c2b2a29282726252423222120#128) := by
  change tweakRequest 1 5 ShrincsMachine.publicSeed (addressBytes adrs)
    (ShrincsBytes.unpack secret).toList = _
  rw [tweakRequest, encodeAddress_compact adrs hfits]
  change frame 1 (ShrincsMachine.publicSeed.toList ++
    (ShrincsBytes.unpack (compactAddress (addressBytes adrs))).toList ++
    (ShrincsBytes.unpack secret).toList) = _
  have hv : ShrincsMachine.publicSeed.toList ++
      (ShrincsBytes.unpack (compactAddress (addressBytes adrs))).toList ++
      (ShrincsBytes.unpack secret).toList =
      (ShrincsMachine.publicSeed ++ ShrincsBytes.unpack (compactAddress (addressBytes adrs)) ++
        ShrincsBytes.unpack secret).toList := by
    rw [Vector.toList_append (xs := ShrincsMachine.publicSeed ++
        ShrincsBytes.unpack (compactAddress (addressBytes adrs))) (ys := ShrincsBytes.unpack secret),
      Vector.toList_append (xs := ShrincsMachine.publicSeed)
        (ys := ShrincsBytes.unpack (compactAddress (addressBytes adrs)))]
  rw [hv, frame_vector]
  simp only [pack_append, ShrincsBytes.pack_unpack, public_seed, BitVec.cast_eq]
  apply congrArg (ShrincsOracleWire.encode (n := 42) 1)
  rw [BitVec.append_assoc']
  simp only [BitVec.cast_eq]

theorem wots_secret_request (leaf : BitVec 9) (chain : BitVec 6) (secret : LegacyGolf.Bytes 16) :
    request (.prf ShrincsMachine.publicSeed (ShrincsBytes.unpack secret) (address 5 leaf chain 0)) =
      ShrincsOracleWire.encode (n := 42) 1
        (secret ++ addressBits 5 leaf chain 0 ++ 0x2f2e2d2c2b2a29282726252423222120#128) := by
  rw [secret_request _ (address_fits _ _ _ _), compact_address]

theorem wots_chain_request (leaf : BitVec 9) (chain : BitVec 6) (step : BitVec 17)
    (value : LegacyGolf.Bytes 16) :
    request (.publicHash (.thash ShrincsMachine.publicSeed (addressBytes (address 0 leaf chain step))
      [ShrincsBytes.unpack value])) =
      ShrincsOracleWire.encode (n := 42) 0
        (value ++ addressBits 0 leaf chain step ++ 0x2f2e2d2c2b2a29282726252423222120#128) := by
  rw [ShrincsForsLeafEncoding.single_leaf_request _ (address_fits _ _ _ _), compact_address]

end ShrincsGolfCandidate.ShrincsKeygenEncoding
#print axioms ShrincsGolfCandidate.ShrincsKeygenEncoding.wots_secret_request
#print axioms ShrincsGolfCandidate.ShrincsKeygenEncoding.wots_chain_request
