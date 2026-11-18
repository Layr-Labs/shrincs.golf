import ShrincsGolfCandidate.ShrincsForsAuthRoutine

/-! Encoding the typed two-node FORS authentication hash. -/
namespace ShrincsGolfCandidate.ShrincsForsPairEncoding
open ShrincsGolfCandidate ShrincsRawOracle ShrincsInputEncoding
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

theorem pair_request (adrs : SLHDSA.Adrs) (hfits : CompactFits adrs)
    (left right : ShrincsGolf.Bytes 16) :
    request (.publicHash (.thash ShrincsMachine.publicSeed (addressBytes adrs)
      [ShrincsBytes.unpack left, ShrincsBytes.unpack right])) =
      ShrincsOracleWire.encode (n := 58) 0
        ((right ++ left) ++ compactAddress (addressBytes adrs) ++
          0x2f2e2d2c2b2a29282726252423222120#128) := by
  simp only [request, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [tweakRequest, encodeAddress_compact adrs hfits]
  change frame 0 (ShrincsMachine.publicSeed.toList ++
    (ShrincsBytes.unpack (compactAddress (addressBytes adrs))).toList ++
    ((ShrincsBytes.unpack left).toList ++ (ShrincsBytes.unpack right).toList)) = _
  have hv : ShrincsMachine.publicSeed.toList ++
      (ShrincsBytes.unpack (compactAddress (addressBytes adrs))).toList ++
      ((ShrincsBytes.unpack left).toList ++ (ShrincsBytes.unpack right).toList) =
      (((ShrincsMachine.publicSeed ++ ShrincsBytes.unpack (compactAddress (addressBytes adrs))) ++
        ShrincsBytes.unpack left) ++ ShrincsBytes.unpack right).toList := by
    simp only [Vector.toList_append, List.append_assoc]
  rw [hv, frame_vector]
  simp only [pack_append, ShrincsBytes.pack_unpack, public_seed, BitVec.cast_eq]
  apply congrArg (ShrincsOracleWire.encode (n := 58) 0)
  rw [BitVec.append_assoc' (x₁ := right) (x₂ := left)
    (x₃ := compactAddress (addressBytes adrs) ++ 0x2f2e2d2c2b2a29282726252423222120#128)]
  simp only [BitVec.cast_eq]
  rw [BitVec.append_assoc' (x₁ := right ++ left)
    (x₂ := compactAddress (addressBytes adrs))
    (x₃ := 0x2f2e2d2c2b2a29282726252423222120#128)]
  rfl

end ShrincsGolfCandidate.ShrincsForsPairEncoding
#print axioms ShrincsGolfCandidate.ShrincsForsPairEncoding.pair_request
