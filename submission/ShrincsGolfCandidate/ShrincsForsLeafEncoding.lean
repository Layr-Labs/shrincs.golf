import ShrincsGolfCandidate.ShrincsForsParsing

/-!
# First FORS leaf request encoding

FORS leaf addresses fit the short oracle address representation. A single leaf
request contains the public seed, that address, and the 16-byte secret value.
-/
namespace ShrincsGolfCandidate.ShrincsForsLeafEncoding
open ShrincsGolfCandidate ShrincsRawOracle ShrincsInputEncoding
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def leafAddress (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 13) : SLHDSA.Adrs :=
  ⟨0, tree.toNat, 3, leaf.toNat, 0, index.toNat⟩

theorem leaf_fits (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 13) :
    CompactFits (leafAddress tree leaf index) := by
  have ht := tree.isLt
  have hl := leaf.isLt
  have hi := index.isLt
  simp only [CompactFits, leafAddress]
  omega

def addressBits (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 13) : ShrincsGolf.Bytes 10 :=
  (index.setWidth 17 ++ (0#6 ++ (leaf ++ (3#3 ++ (tree ++ 0#3))))).setWidth 80

theorem compact_leaf (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 13) :
    compactAddress (addressBytes (leafAddress tree leaf index)) = addressBits tree leaf index := by
  obtain ⟨hl, ht, hy, h1, h2, h3⟩ := leaf_fits tree leaf index
  have hd : SLHDSA.Adrs.fromCompressedSha2 (addressBytes (leafAddress tree leaf index)).toList =
      leafAddress tree leaf index := by
    simpa [addressBytes] using SLHDSA.Adrs.fromCompressedSha2_compressSha2
      (leafAddress tree leaf index)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
  rw [compactAddress, hd]
  simp only [leafAddress, addressBits, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The complete raw encoding of one typed FORS leaf hash. -/
theorem single_leaf_request (adrs : SLHDSA.Adrs) (hfits : CompactFits adrs)
    (value : ShrincsGolf.Bytes 16) :
    request (.publicHash (.thash ShrincsMachine.publicSeed (addressBytes adrs)
      [ShrincsBytes.unpack value])) =
      ShrincsOracleWire.encode (n := 42) 0
        (value ++ compactAddress (addressBytes adrs) ++
          0x2f2e2d2c2b2a29282726252423222120#128) := by
  change tweakRequest 0 4 ShrincsMachine.publicSeed (addressBytes adrs)
    (ShrincsBytes.unpack value).toList = _
  rw [tweakRequest, encodeAddress_compact adrs hfits]
  change frame 0 (ShrincsMachine.publicSeed.toList ++
    (ShrincsBytes.unpack (compactAddress (addressBytes adrs))).toList ++
    (ShrincsBytes.unpack value).toList) = _
  have hv : ShrincsMachine.publicSeed.toList ++
      (ShrincsBytes.unpack (compactAddress (addressBytes adrs))).toList ++
      (ShrincsBytes.unpack value).toList =
      (ShrincsMachine.publicSeed ++ ShrincsBytes.unpack (compactAddress (addressBytes adrs)) ++
        ShrincsBytes.unpack value).toList := by
    rw [Vector.toList_append (xs := ShrincsMachine.publicSeed ++
        ShrincsBytes.unpack (compactAddress (addressBytes adrs))) (ys := ShrincsBytes.unpack value),
      Vector.toList_append (xs := ShrincsMachine.publicSeed)
        (ys := ShrincsBytes.unpack (compactAddress (addressBytes adrs)))]
  rw [hv, frame_vector]
  simp only [pack_append, ShrincsBytes.pack_unpack, public_seed, BitVec.cast_eq]
  apply congrArg (ShrincsOracleWire.encode (n := 42) 0)
  rw [BitVec.append_assoc']
  simp only [BitVec.cast_eq]

end ShrincsGolfCandidate.ShrincsForsLeafEncoding
#print axioms ShrincsGolfCandidate.ShrincsForsLeafEncoding.single_leaf_request
