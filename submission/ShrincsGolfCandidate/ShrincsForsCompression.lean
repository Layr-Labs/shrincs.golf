import ShrincsGolfCandidate.ShrincsForsRootMemory
import ShrincsGolfCandidate.ShrincsKeygenCompressPayload
import ShrincsGolfCandidate.ShrincsForsRootsHash
import ShrincsGolfCandidate.ShrincsBoundedAddress

/-! The final FORS hash compresses the ten recovered roots in their original order. -/
namespace ShrincsGolfCandidate.ShrincsForsCompression
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthRoot (inputNode)
open ShrincsBoundedAddress (address addressBits)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def node (s : MachineState) (i : Fin 10) : Bytes 16 := inputNode s 16776424 i.val

def payload (s : MachineState) : Bytes 160 :=
  s.getMem 16776576#64 ++ s.getMem 16776568#64 ++ s.getMem 16776560#64 ++ s.getMem 16776552#64 ++ s.getMem 16776544#64 ++ s.getMem 16776536#64 ++ s.getMem 16776528#64 ++ s.getMem 16776520#64 ++ s.getMem 16776512#64 ++ s.getMem 16776504#64 ++ s.getMem 16776496#64 ++ s.getMem 16776488#64 ++ s.getMem 16776480#64 ++ s.getMem 16776472#64 ++ s.getMem 16776464#64 ++ s.getMem 16776456#64 ++ s.getMem 16776448#64 ++ s.getMem 16776440#64 ++ s.getMem 16776432#64 ++ s.getMem 16776424#64

theorem payload_nodes (s : MachineState) :
    (List.ofFn fun i : Fin 10 => ShrincsBytes.unpack (node s i)).flatMap Vector.toList =
      (ShrincsBytes.unpack (payload s)).toList := by
  have split2 (a : Bytes 8) (b : Bytes 8) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split3 (a : Bytes 8) (b : Bytes 16) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split4 (a : Bytes 8) (b : Bytes 24) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split5 (a : Bytes 8) (b : Bytes 32) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split6 (a : Bytes 8) (b : Bytes 40) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split7 (a : Bytes 8) (b : Bytes 48) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split8 (a : Bytes 8) (b : Bytes 56) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split9 (a : Bytes 8) (b : Bytes 64) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split10 (a : Bytes 8) (b : Bytes 72) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split11 (a : Bytes 8) (b : Bytes 80) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split12 (a : Bytes 8) (b : Bytes 88) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split13 (a : Bytes 8) (b : Bytes 96) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split14 (a : Bytes 8) (b : Bytes 104) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split15 (a : Bytes 8) (b : Bytes 112) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split16 (a : Bytes 8) (b : Bytes 120) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split17 (a : Bytes 8) (b : Bytes 128) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split18 (a : Bytes 8) (b : Bytes 136) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split19 (a : Bytes 8) (b : Bytes 144) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  have split20 (a : Bytes 8) (b : Bytes 152) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using ShrincsKeygenCompressPayload.unpack_append a b
  unfold payload
  rw [split20, split19, split18, split17, split16, split15, split14, split13, split12, split11, split10, split9, split8, split7, split6, split5, split4, split3, split2]
  simp only [Vector.toList_append, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, node, inputNode]
  simp only [split2, Vector.toList_append, List.append_assoc]
  norm_num

def called (s : MachineState) : MachineState := ShrincsForsRootsCall.callRoots.res.toState s

theorem called_node (s : MachineState) (i : Fin 10) : node (called s) i = node s i := by
  have hw (j : Fin 20) :
      (called s).getMem (BitVec.ofNat 64 (16776424+8*j.val)) =
        s.getMem (BitVec.ofNat 64 (16776424+8*j.val)) := by
    change (ShrincsForsRootsCall.callRoots.res.toState s).getMem
      (Addr.eval s ⟨none, BitVec.ofNat 64 (16776424+8*j.val)⟩) =
      E.eval s (.ld (.c (BitVec.ofNat 64 (16776424+8*j.val))))
    exact Result.toState_getMem_of_read ShrincsForsRootsCall.callRoots.res s (cfg := {})
      (by fin_cases j <;> rfl) (by simp [Oblig.all])
  exact congrArg₂ BitVec.append
    (by simpa only [Fin.val_mk, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
        Nat.reduceMul, Nat.add_assoc] using
      hw ⟨2*i.val+1, by have := i.isLt; omega⟩)
    (by simpa only [Fin.val_mk, ← Nat.mul_assoc, Nat.reduceMul] using
      hw ⟨2*i.val, by have := i.isLt; omega⟩)

shrincs_expr address0 :=
  ((readMem {} ⟨none, 16777064⟩ ShrincsForsRootsCall.callRoots.res.st.mem).getD (.c 0, [])).1

private theorem word0 (s : MachineState) :
    (called s).getMem 16777064#64 = address0.res.eval s :=
  Result.toState_getMem_of_read ShrincsForsRootsCall.callRoots.res s
    (show readMem {} ⟨none, 16777064⟩ ShrincsForsRootsCall.callRoots.res.st.mem =
      some (address0.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address0)
    (by simp [Oblig.all])

shrincs_expr address1 :=
  ((readMem {} ⟨none, 16777072⟩ ShrincsForsRootsCall.callRoots.res.st.mem).getD (.c 0, [])).1

private theorem word1 (s : MachineState) :
    (called s).getMem 16777072#64 = address1.res.eval s :=
  Result.toState_getMem_of_read ShrincsForsRootsCall.callRoots.res s
    (show readMem {} ⟨none, 16777072⟩ ShrincsForsRootsCall.callRoots.res.st.mem =
      some (address1.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address1)
    (by simp [Oblig.all])

shrincs_expr address2 :=
  ((readMem {} ⟨none, 16777080⟩ ShrincsForsRootsCall.callRoots.res.st.mem).getD (.c 0, [])).1

private theorem word2 (s : MachineState) :
    (called s).getMem 16777080#64 = address2.res.eval s :=
  Result.toState_getMem_of_read ShrincsForsRootsCall.callRoots.res s
    (show readMem {} ⟨none, 16777080⟩ ShrincsForsRootsCall.callRoots.res.st.mem =
      some (address2.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address2)
    (by simp [Oblig.all])

shrincs_expr address3 :=
  ((readMem {} ⟨none, 16777088⟩ ShrincsForsRootsCall.callRoots.res.st.mem).getD (.c 0, [])).1

private theorem word3 (s : MachineState) :
    (called s).getMem 16777088#64 = address3.res.eval s :=
  Result.toState_getMem_of_read ShrincsForsRootsCall.callRoots.res s
    (show readMem {} ⟨none, 16777088⟩ ShrincsForsRootsCall.callRoots.res.st.mem =
      some (address3.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address3)
    (by simp [Oblig.all])

theorem packed_address (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsForsRootsFrame.packedAddress (called s) = addressBits 0 tree 4 leaf 0 0 := by
  unfold ShrincsForsRootsFrame.packedAddress
  rw [word0, word1, word2, word3]
  norm_num [ShrincsForsRootsFrame.low32, ShrincsForsRootsFrame.high32,
    address0.res, address1.res, address2.res, address3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset, ht, hl, addressBits]
  all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend]

open ShrincsRawOracle ShrincsInputEncoding

theorem compression_request (adrs : SLHDSA.Adrs) (hfits : CompactFits adrs)
    (value : LegacyGolf.Bytes 160) (nodes : List ShrincsSha2.Node)
    (hnodes : nodes.flatMap Vector.toList = (ShrincsBytes.unpack value).toList) :
    request (.publicHash (.thash ShrincsMachine.publicSeed (addressBytes adrs) nodes)) =
      ShrincsOracleWire.encode (n := 186) 0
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
  apply congrArg (ShrincsOracleWire.encode (n := 186) 0)
  rw [BitVec.append_assoc']
  simp only [BitVec.cast_eq]


theorem query_payload (s : MachineState) :
    ShrincsForsRootsFrame.rootsQuery s =
      ShrincsOracleWire.encode (n := 186) 0
        (payload s ++ ShrincsForsRootsFrame.packedAddress s ++
          0x2f2e2d2c2b2a29282726252423222120#128) := rfl

theorem query (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsForsRootsFrame.rootsQuery (called s) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (address 0 tree 4 leaf 0 0))
        (List.ofFn fun i : Fin 10 => ShrincsBytes.unpack (node s i)))) := by
  have hp := payload_nodes (called s)
  simp only [called_node] at hp
  rw [compression_request _ (ShrincsBoundedAddress.address_fits _ _ _ _ _ _) _ _ hp,
    ShrincsBoundedAddress.compact_address]
  rw [query_payload, packed_address s tree leaf ht hl]

end ShrincsGolfCandidate.ShrincsForsCompression
#print axioms ShrincsGolfCandidate.ShrincsForsCompression.query
