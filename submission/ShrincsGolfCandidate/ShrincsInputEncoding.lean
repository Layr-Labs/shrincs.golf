import ShrincsGolfCandidate.ShrincsLoadedInputs

/-!
# First verifier query refinement

The loaded signature prefix is the functional signature's randomizer. Combined
with the message, public root, and fixed public seed, the compiled verifier's
first HASH request is exactly the functional H_msg request. This result includes
the complete 256-bit oracle answer and an arbitrary machine continuation.
-/

namespace ShrincsGolfCandidate.ShrincsInputEncoding
open ShrincsGolfCandidate
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
theorem pack_append {n m : Nat} (a : SLHDSA.Bytes n) (b : SLHDSA.Bytes m) :
    ShrincsBytes.pack (a ++ b) =
      (ShrincsBytes.pack b ++ ShrincsBytes.pack a).cast (by omega : 8*m + 8*n = 8*(n+m)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ShrincsBytes.getLsbD_pack _ _ hi, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h : i < 8*n
  · rw [if_pos h, ShrincsBytes.getLsbD_pack _ _ h]
    simp [show i / 8 < n by omega]
  · rw [if_neg h, ShrincsBytes.getLsbD_pack _ _ (by omega)]
    have hd : (i - 8*n) / 8 = i / 8 - n := by omega
    have hm : (i - 8*n) % 8 = i % 8 := by omega
    simp [Vector.getElem_append, show ¬ i / 8 < n by omega, hd, hm]

theorem public_seed : ShrincsBytes.pack ShrincsMachine.publicSeed =
    0x2f2e2d2c2b2a29282726252423222120#128 := by decide

theorem frame_vector {n : Nat} (domain : BitVec 8) (v : SLHDSA.Bytes n) :
    ShrincsRawOracle.frame domain v.toList = ShrincsOracleWire.encode domain (ShrincsBytes.pack v) := by
  cases v with
  | mk a ha =>
    simp only [ShrincsRawOracle.frame, Vector.toList, Array.length_toList, Array.toArray_toList]
    subst n
    rfl

theorem hmsg_request (r seed root : ShrincsSha2.Node) (message : SLHDSA.Bytes 32) :
    ShrincsRawOracle.request (.publicHash (.hmsg r seed root message.toList)) =
      ShrincsOracleWire.encode (n := 80) 3
        (ShrincsBytes.pack message ++ ShrincsBytes.pack root ++
          ShrincsBytes.pack seed ++ ShrincsBytes.pack r) := by
  change ShrincsRawOracle.frame 3
    (r.toList ++ seed.toList ++ root.toList ++ message.toList) = _
  have hv : r.toList ++ seed.toList ++ root.toList ++ message.toList =
      (r ++ seed ++ root ++ message).toList := by
    rw [Vector.toList_append (xs := r ++ seed ++ root) (ys := message),
      Vector.toList_append (xs := r ++ seed) (ys := root),
      Vector.toList_append (xs := r) (ys := seed)]
  rw [hv, frame_vector]
  simp only [pack_append, BitVec.cast_eq]
  apply congrArg (ShrincsOracleWire.encode (n := 80) 3)
  rw [BitVec.append_assoc', BitVec.append_assoc']
  simp only [BitVec.cast_eq]

theorem encoded_randomizer (s : ShrincsSha2.Signature) :
    (ShrincsBytes.unpack (ShrincsCompact.signatureWire s)).toList.take 16 =
      s.randomness.toList := by
  have h := SLHDSA.encodeSignature_randomness_slice ShrincsSha2.validated ShrincsSha2.atomicCodec s
  change (SLHDSA.encodeSignature ShrincsSha2.validated ShrincsSha2.atomicCodec s).take 16 = _ at h
  have hu : ShrincsBytes.unpack (ShrincsCompact.signatureWire s) =
      (SLHDSA.signatureCodec ShrincsSha2.validated ShrincsSha2.atomicCodec).equiv s :=
    ShrincsBytes.unpack_pack _
  rw [hu]
  exact h

theorem unpack_prefix {n m : Nat} (v : ShrincsGolf.Bytes n) (r : SLHDSA.Bytes m)
    (h : (ShrincsBytes.unpack v).toList.take m = r.toList) :
    ShrincsBytes.unpack (v.extractLsb' 0 (8*m)) = r := by
  apply Vector.ext
  intro i hi
  have he := congrArg (fun l => l[i]?) h
  simp [hi] at he
  have hei : (ShrincsBytes.unpack v)[i]? = some r[i] := by simpa using he
  have hin : i < n := by
    by_contra hn
    simp [Vector.getElem?_eq_none (by omega : n ≤ i)] at hei
  have heq : (ShrincsBytes.unpack v)[i] = r[i] := by simpa [hin] using hei
  rw [← heq]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [ShrincsBytes.unpack, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec,
    BitVec.getLsbD_extractLsb']
  simp [show j < 8 by omega, show 8*i+j < 8*m by omega]

/-- The decoded randomizer is the low 128 bits of every wire signature. -/
theorem signature_randomizer (sig : ShrincsGolf.Bytes 5776) :
    (ShrincsCompact.signatureWire.symm sig).randomness =
      ShrincsBytes.unpack (sig.extractLsb' 0 128) := by
  obtain ⟨s, rfl⟩ := ShrincsCompact.signatureWire.surjective sig
  rw [Equiv.symm_apply_apply]
  exact (unpack_prefix _ _ (encoded_randomizer s)).symm

/-- The machine digest request equals the functional verifier's H_msg request. -/
theorem input_query (message : ShrincsGolf.Message) (pk : ShrincsGolf.PublicKey)
    (sig : ShrincsGolf.Bytes 5776) :
    ShrincsLoadedInputs.inputQuery message pk sig =
      ShrincsRawOracle.request (.publicHash (.hmsg
        (ShrincsCompact.signatureWire.symm sig).randomness ShrincsMachine.publicSeed
        (ShrincsBytes.unpack pk) (ShrincsBytes.unpack message).toList)) := by
  rw [hmsg_request, signature_randomizer, public_seed]
  simp only [ShrincsBytes.pack_unpack]
  rfl

open ShrincsGolf ShrincsGolf.Riscv

/-- Exact refinement of the verifier prefix through its first oracle query.
The remaining machine execution is retained without assumptions on the answer. -/
theorem execute_first_query (message : Message) (pk : PublicKey)
    (sig : Bytes 5776) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 1073)
      (ShrincsLoadedInputs.loaded message pk sig) = (do
      let answer ← OracleSpec.query (spec := HashSpec)
        (ShrincsRawOracle.request (.publicHash (.hmsg
          (ShrincsCompact.signatureWire.symm sig).randomness ShrincsMachine.publicSeed
          (ShrincsBytes.unpack pk) (ShrincsBytes.unpack message).toList)))
      (fun r : Execution => r.charge 1672 2) <$>
        execute ShrincsMachine.verifyImage fuel
          (writeHash (ShrincsVerifyEntry.prepare.res.toState
            (ShrincsLoadedInputs.loaded message pk sig)) answer)) := by
  rw [ShrincsLoadedInputs.execute_inputs, input_query]

end ShrincsGolfCandidate.ShrincsInputEncoding

#print axioms ShrincsGolfCandidate.ShrincsInputEncoding.input_query


#print axioms ShrincsGolfCandidate.ShrincsInputEncoding.execute_first_query
