import ShrincsGolfCandidate.ShrincsKeygenEncoding

/-! The typed WOTS public-key compression has the machine's exact raw framing. -/
namespace ShrincsGolfCandidate.ShrincsKeygenCompressEncoding
open ShrincsGolfCandidate ShrincsRawOracle ShrincsInputEncoding
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem compression_request (adrs : SLHDSA.Adrs) (hfits : CompactFits adrs)
    (value : ShrincsGolf.Bytes 560) (nodes : List ShrincsSha2.Node)
    (hnodes : nodes.flatMap Vector.toList = (ShrincsBytes.unpack value).toList) :
    request (.publicHash (.thash ShrincsMachine.publicSeed (addressBytes adrs) nodes)) =
      ShrincsOracleWire.encode (n := 586) 0
        (value ++ compactAddress (addressBytes adrs) ++
          0x2f2e2d2c2b2a29282726252423222120#128) := by
  change tweakRequest 0 4 ShrincsMachine.publicSeed (addressBytes adrs)
    (nodes.flatMap Vector.toList) = _
  rw [hnodes]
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
  apply congrArg (ShrincsOracleWire.encode (n := 586) 0)
  rw [BitVec.append_assoc']
  simp only [BitVec.cast_eq]

end ShrincsGolfCandidate.ShrincsKeygenCompressEncoding
#print axioms ShrincsGolfCandidate.ShrincsKeygenCompressEncoding.compression_request
