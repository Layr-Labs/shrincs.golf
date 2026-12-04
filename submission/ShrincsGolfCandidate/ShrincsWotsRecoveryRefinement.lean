import ShrincsGolfCandidate.ShrincsWotsRecoveredEndpoints
import ShrincsGolfCandidate.ShrincsWotsCompressQuery
import ShrincsGolfCandidate.ShrincsKeygenCompressPayload
import ShrincsGolfCandidate.ShrincsKeygenCompressEncoding

/-! The compiled WOTS recovery returns the reference public key, including the
exact byte encoding of the endpoint-compression query. -/
namespace ShrincsGolfCandidate.ShrincsWotsRecoveryRefinement
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsRecoveredEndpoints (node signature)
open ShrincsWotsCompressQuery (mapped mapping)
open ShrincsBoundedAddress (address addressBits)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem mapped_node (s : MachineState) (i : Fin 35) :
    ShrincsKeygenWotsEndpoints.node (mapped s) i = node s i := by
  fin_cases i <;> rfl

theorem call_node (s : MachineState) (i : Fin 35) :
    node (ShrincsWotsCompressExecution.called s) i = node s i := by
  unfold node
  apply congrArg₂ BitVec.append
  all_goals
    apply ShrincsWotsEndpointMemory.compress_call_memory
    simp only [ShrincsWotsEndpointMemory.Protected, BitVec.toNat_ofNat]
    have := i.isLt
    omega

def payload (s : MachineState) : Bytes 560 :=
  ShrincsKeygenCompressFrame.payload (mapped s)

theorem payload_nodes (s : MachineState) :
    (List.ofFn fun i : Fin 35 => ShrincsBytes.unpack (node s i)).flatMap Vector.toList =
      (ShrincsBytes.unpack (payload s)).toList := by
  have h := ShrincsKeygenCompressPayload.payload_nodes (mapped s)
  simpa only [mapped_node, payload] using h

theorem called_payload_nodes (s : MachineState) :
    (List.ofFn fun i : Fin 35 => ShrincsBytes.unpack (node s i)).flatMap Vector.toList =
      (ShrincsBytes.unpack (payload (ShrincsWotsCompressExecution.called s))).toList := by
  have h := payload_nodes (ShrincsWotsCompressExecution.called s)
  simpa only [call_node] using h

shrincs_expr address0 :=
  ((readMem {} ⟨none, 16777064⟩ ShrincsWotsCompressCall.callHash.res.st.mem).getD (.c 0, [])).1

shrincs_expr address1 :=
  ((readMem {} ⟨none, 16777072⟩ ShrincsWotsCompressCall.callHash.res.st.mem).getD (.c 0, [])).1

shrincs_expr address2 :=
  ((readMem {} ⟨none, 16777080⟩ ShrincsWotsCompressCall.callHash.res.st.mem).getD (.c 0, [])).1

shrincs_expr address3 :=
  ((readMem {} ⟨none, 16777088⟩ ShrincsWotsCompressCall.callHash.res.st.mem).getD (.c 0, [])).1

private theorem address_word0 (s : MachineState) :
    (ShrincsWotsCompressExecution.called s).getMem 16777064#64 = address0.res.eval s :=
  Result.toState_getMem_of_read ShrincsWotsCompressCall.callHash.res s
    (show readMem {} ⟨none, 16777064⟩ ShrincsWotsCompressCall.callHash.res.st.mem =
      some (address0.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address0)
    (by simp [Oblig.all])

private theorem address_word1 (s : MachineState) :
    (ShrincsWotsCompressExecution.called s).getMem 16777072#64 = address1.res.eval s :=
  Result.toState_getMem_of_read ShrincsWotsCompressCall.callHash.res s
    (show readMem {} ⟨none, 16777072⟩ ShrincsWotsCompressCall.callHash.res.st.mem =
      some (address1.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address1)
    (by simp [Oblig.all])

private theorem address_word2 (s : MachineState) :
    (ShrincsWotsCompressExecution.called s).getMem 16777080#64 = address2.res.eval s :=
  Result.toState_getMem_of_read ShrincsWotsCompressCall.callHash.res s
    (show readMem {} ⟨none, 16777080⟩ ShrincsWotsCompressCall.callHash.res.st.mem =
      some (address2.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address2)
    (by simp [Oblig.all])

private theorem address_word3 (s : MachineState) :
    (ShrincsWotsCompressExecution.called s).getMem 16777088#64 = address3.res.eval s :=
  Result.toState_getMem_of_read ShrincsWotsCompressCall.callHash.res s
    (show readMem {} ⟨none, 16777088⟩ ShrincsWotsCompressCall.callHash.res.st.mem =
      some (address3.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address3)
    (by simp [Oblig.all])

theorem compression_address (s : MachineState) (layer : BitVec 3)
    (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsKeygenCompressFrame.packedAddress (mapped (ShrincsWotsCompressExecution.called s)) =
      addressBits layer tree 1 leaf 0 0 := by
  unfold ShrincsKeygenCompressFrame.packedAddress
  change
    (ShrincsKeygenCompressFrame.high32 ((ShrincsWotsCompressExecution.called s).getMem 16777088#64)
      >>> 15).setWidth 8 ++
    (ShrincsKeygenCompressFrame.high32 ((ShrincsWotsCompressExecution.called s).getMem 16777088#64)
      >>> 7).setWidth 8 ++
    (((((ShrincsWotsCompressExecution.called s).getMem 16777064#64).setWidth 32).setWidth 64) |||
      ((ShrincsWotsCompressExecution.called s).getMem 16777072#64 <<< 3) |||
      (ShrincsKeygenCompressFrame.low32 ((ShrincsWotsCompressExecution.called s).getMem 16777080#64) <<< 39) |||
      (ShrincsKeygenCompressFrame.high32 ((ShrincsWotsCompressExecution.called s).getMem 16777080#64) <<< 42) |||
      (ShrincsKeygenCompressFrame.low32 ((ShrincsWotsCompressExecution.called s).getMem 16777088#64) <<< 51) |||
      (ShrincsKeygenCompressFrame.high32 ((ShrincsWotsCompressExecution.called s).getMem 16777088#64) <<< 57)) = _
  rw [address_word0, address_word1, address_word2, address_word3]
  norm_num [ShrincsKeygenCompressFrame.low32, ShrincsKeygenCompressFrame.high32,
    address0.res, address1.res, address2.res, address3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    hl, ht, hk, addressBits]
  all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem compression_query (s : MachineState) (layer : BitVec 3)
    (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) (nodes : List ShrincsSha2.Node)
    (hnodes : nodes.flatMap Vector.toList =
      (ShrincsBytes.unpack (payload (ShrincsWotsCompressExecution.called s))).toList) :
    ShrincsWotsCompressExecution.query s =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (address layer tree 1 leaf 0 0)) nodes)) := by
  rw [ShrincsWotsCompressExecution.query, ShrincsWotsCompressQuery.frame_query,
    ShrincsKeygenCompressEncoding.compression_request _
      (ShrincsBoundedAddress.address_fits _ _ _ _ _ _) _ _ hnodes,
    ShrincsWotsCompressQuery.query, ShrincsKeygenCompressFrame.compressQuery,
    compression_address s layer tree leaf hl ht hk, ShrincsBoundedAddress.compact_address]
  rfl

private theorem address_key (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) :
    ShrincsSha2.primitives.core.adrsToKey (address layer tree 1 leaf 0 0) =
      ShrincsRawOracle.addressBytes (address layer tree 1 leaf 0 0) := by
  have hl := layer.isLt
  have ht := tree.isLt
  have hk := leaf.isLt
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · simp [address, SLHDSA.Adrs.isCanonical, SLHDSA.Adrs.Fits, SLHDSA.AddrType.ofCode]
    omega
  all_goals
    simp only [address, SLHDSA.Adrs.Fits]
    norm_num
    omega

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

theorem raw_compress (hash : Hash) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (nodes : List ShrincsSha2.Node) :
    (ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed
      (address layer tree 1 leaf 0 0) nodes =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed
          (ShrincsRawOracle.addressBytes (address layer tree 1 leaf 0 0)) nodes)))).extractLsb' 0 128) := by
  simp only [SLHDSA.Primitives.Tl, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers,
    ShrincsRawOracle.handler, simulateQ_map, simulateQ_HasQuery_query, id_map_apply,
    ShrincsRawOracle.output]
  rw [address_key]

theorem compress_node (hash : Hash) (s : MachineState) (layer : BitVec 3)
    (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) (nodes : List ShrincsSha2.Node)
    (hnodes : nodes.flatMap Vector.toList =
      (ShrincsBytes.unpack (payload (ShrincsWotsCompressExecution.called s))).toList) :
    let t := ShrincsWotsCompressExecution.returned s (hash (ShrincsWotsCompressExecution.query s))
    ShrincsBytes.unpack (t.getReg .x11 ++ t.getReg .x10) =
      (ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed
        (address layer tree 1 leaf 0 0) nodes := by
  dsimp only
  rw [ShrincsWotsCompressExecution.returned, ShrincsWotsCompressReturn.returned_node,
    compression_query s layer tree leaf hl ht hk nodes hnodes, raw_compress]

private theorem ofFn_get {α : Type} {n : Nat} (v : Vector α n) :
    List.ofFn (fun i : Fin n => v.get i) = v.toList := by
  have h : Vector.ofFn (fun i : Fin n => v.get i) = v := Vector.ofFn_getElem
  exact Vector.toList_ofFn.symm.trans (congrArg Vector.toList h)

theorem layer_node (hash : Hash) (s : MachineState) (layer : Fin 5)
    (tree : BitVec 36) (leaf : BitVec 9)
    (ht : s.getReg .x8 = tree.setWidth 64) (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack ((ShrincsLayerExecution.compressed hash s layer).getReg .x11 ++
      (ShrincsLayerExecution.compressed hash s layer).getReg .x10) =
      SLHDSA.wotsPkFromSig (ShrincsWotsSecurity.rawPrimitives hash)
        (signature (ShrincsLayerChains.prepared s layer))
        (ShrincsBytes.unpack (ShrincsWotsChecksumRefinement.message s))
        ShrincsMachine.publicSeed
        (address (BitVec.ofNat 3 layer.val) tree 0 leaf 0 0) := by
  let t := (ShrincsLayerChains.trace hash s layer).state
  have initial : ShrincsWotsRecoveredEndpoints.Values hash
      (ShrincsLayerChains.prepared s layer) (BitVec.ofNat 3 layer.val) tree leaf 0
      (ShrincsLayerChains.prepared s layer) := by
    refine ⟨ShrincsLayerPrepare.outer_invariant s layer, ?_, ?_, ?_,
      fun _ => rfl, fun _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · rw [ShrincsLayerChains.prepared, (ShrincsLayerPrepare.parameters s layer).2.1]
      fin_cases layer <;> rfl
    · fin_cases layer <;> exact ht
    · fin_cases layer <;> exact hk
  have hv := ShrincsWotsRecoveredEndpoints.loop_values hash
    (ShrincsLayerChains.prepared s layer) (BitVec.ofNat 3 layer.val) tree leaf
    35 0 _ (by decide) initial
  have hn := congrArg List.ofFn
    (funext (ShrincsWotsRecoveredEndpoints.layer_endpoints hash s layer tree leaf ht hk))
  have hn' := hn.trans (ofFn_get
    (SLHDSA.wotsPkFromSigTops (ShrincsWotsSecurity.rawPrimitives hash)
      (signature (ShrincsLayerChains.prepared s layer))
      (ShrincsBytes.unpack (ShrincsWotsChecksumRefinement.message s))
      ShrincsMachine.publicSeed (address (BitVec.ofNat 3 layer.val) tree 0 leaf 0 0)))
  have hp := (congrArg (fun ns : List ShrincsSha2.Node => ns.flatMap Vector.toList) hn').symm.trans
    (called_payload_nodes t)
  rw [SLHDSA.wotsPkFromSig_eq_tl]
  have ha : SLHDSA.wotsPkAdrs (address (BitVec.ofNat 3 layer.val) tree 0 leaf 0 0) =
      address (BitVec.ofNat 3 layer.val) tree 1 leaf 0 0 := by
    simp [SLHDSA.wotsPkAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
      SLHDSA.Adrs.getKeyPairAddress, address, SLHDSA.AddrType.toCode]
  rw [ha]
  exact compress_node hash t _ tree leaf hv.layerReg hv.treeReg hv.leafReg _ hp

end ShrincsGolfCandidate.ShrincsWotsRecoveryRefinement
#print axioms ShrincsGolfCandidate.ShrincsWotsRecoveryRefinement.layer_node
