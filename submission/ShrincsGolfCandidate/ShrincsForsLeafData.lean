import ShrincsGolfCandidate.ShrincsInputEncoding

/-!
# The first FORS secret in the signature wire

The first tree's secret value occupies signature bytes 16 through 31. This
follows from the canonical signature codec, for every wire signature.
-/
namespace ShrincsGolfCandidate.ShrincsForsLeafData
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem encoded_secret (s : ShrincsSha2.Signature) :
    ((ShrincsBytes.unpack (ShrincsCompact.signatureWire s)).toList.drop 16).take 16 =
      s.fors[0].sk.toList := by
  have h := SLHDSA.encodeSignature_forsSecret_slice ShrincsSha2.validated
    ShrincsSha2.atomicCodec s ⟨0, by decide⟩
  change ((SLHDSA.encodeSignature ShrincsSha2.validated ShrincsSha2.atomicCodec s).drop 16).take 16 = _ at h
  have hu : ShrincsBytes.unpack (ShrincsCompact.signatureWire s) =
      (SLHDSA.signatureCodec ShrincsSha2.validated ShrincsSha2.atomicCodec).equiv s :=
    ShrincsBytes.unpack_pack _
  rw [hu]
  exact h

/-- A canonical byte slice agrees with extraction from the packed input. -/
theorem unpack_slice {n m : Nat} (a : ShrincsGolf.Bytes n) (r : SLHDSA.Bytes m) (start : Nat)
    (h : ((ShrincsBytes.unpack a).toList.drop start).take m = r.toList) :
    ShrincsBytes.unpack (n := m) (a.extractLsb' (8 * start) (8 * m)) = r := by
  apply Vector.ext
  intro i hi
  have he := congrArg (fun l => l[i]?) h
  simp [hi] at he
  have hei : (ShrincsBytes.unpack a)[start + i]? = some r[i] := by simpa using he
  have hin : start + i < n := by
    by_contra hn
    simp [Vector.getElem?_eq_none (by omega : n ≤ start + i)] at hei
  have heq : (ShrincsBytes.unpack a)[start + i] = r[i] := by simpa [hin] using hei
  rw [← heq]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [ShrincsBytes.unpack, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec,
    BitVec.getLsbD_extractLsb']
  simp [show j < 8 by omega, show 8*i+j < 8*m by omega,
    show 8*start + (8*i+j) = 8*(start+i)+j by omega]

theorem signature_secret (sig : ShrincsGolf.Bytes 5776) :
    (ShrincsCompact.signatureWire.symm sig).fors[0].sk =
      ShrincsBytes.unpack (n := 16) (sig.extractLsb' 128 128) := by
  obtain ⟨s, rfl⟩ := ShrincsCompact.signatureWire.surjective sig
  rw [Equiv.symm_apply_apply]
  exact (unpack_slice _ _ 16 (encoded_secret s)).symm

end ShrincsGolfCandidate.ShrincsForsLeafData

#print axioms ShrincsGolfCandidate.ShrincsForsLeafData.signature_secret
