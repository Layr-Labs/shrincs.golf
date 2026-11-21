import ShrincsGolfCandidate.ShrincsSignCompressContext
import ShrincsGolfCandidate.ShrincsSignCompressValues

/-! Every signing XMSS leaf equals the reference WOTS public key. -/
namespace ShrincsGolfCandidate.ShrincsSignLeafRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignLeafExecution (answer compressResult compressed result)
open ShrincsSignChainRefinement (node)
open ShrincsSignCompressPayload (payload)
open ShrincsSignChainResult (seed)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem address_key (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) :
    ShrincsSha2.primitives.core.adrsToKey (ShrincsBoundedAddress.address layer tree 1 leaf 0 0) =
      ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 1 leaf 0 0) := by
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · have hl := layer.isLt
    have ht := tree.isLt
    have hk := leaf.isLt
    simp [ShrincsBoundedAddress.address, SLHDSA.Adrs.isCanonical, SLHDSA.Adrs.Fits,
      SLHDSA.AddrType.ofCode]
    omega
  · have hl := layer.isLt
    simp only [ShrincsBoundedAddress.address, SLHDSA.Adrs.Fits]
    norm_num
    omega
  · have ht := tree.isLt
    simp only [ShrincsBoundedAddress.address, SLHDSA.Adrs.Fits]
    norm_num
    omega

private theorem pk_address (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) :
    SLHDSA.wotsPkAdrs (ShrincsBoundedAddress.address layer tree 0 leaf 0 0) =
      ShrincsBoundedAddress.address layer tree 1 leaf 0 0 := by
  simp [SLHDSA.wotsPkAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
    SLHDSA.Adrs.getKeyPairAddress, ShrincsBoundedAddress.address, SLHDSA.AddrType.toCode]

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem raw_compress (hash : Hash) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (nodes : List ShrincsSha2.Node) :
    (ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed
      (ShrincsBoundedAddress.address layer tree 1 leaf 0 0) nodes =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed
          (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 1 leaf 0 0)) nodes)))).extractLsb' 0 128) := by
  simp only [SLHDSA.Primitives.Tl, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers,
    ShrincsRawOracle.handler, simulateQ_map, simulateQ_HasQuery_query, id_map_apply,
    ShrincsRawOracle.output]
  rw [address_key]

theorem compress_answer (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (nodes : List ShrincsSha2.Node)
    (hnodes : nodes.flatMap Vector.toList = (ShrincsBytes.unpack (payload depth s)).toList) :
    answer hash depth s = hash (ShrincsRawOracle.request (.publicHash
      (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 1 leaf 0 0)) nodes))) := by
  unfold answer
  rw [ShrincsSignCompressContext.query depth s layer tree leaf hlayer htree hleaf nodes hnodes]
  exact evalWithAnswerFn_query _ _

theorem compress_node (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (nodes : List ShrincsSha2.Node)
    (hnodes : nodes.flatMap Vector.toList = (ShrincsBytes.unpack (payload depth s)).toList) :
    ShrincsBytes.unpack (node (compressResult hash depth s)) =
      (ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 1 leaf 0 0) nodes := by
  have hbits : node (compressResult hash depth s) = (answer hash depth s).extractLsb' 0 128 :=
    ShrincsSignCompressValues.node depth ((ShrincsSignLeafExecution.callCompress depth).toState s)
      (answer hash depth s)
  have hr := congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) hbits
  rw [compress_answer hash depth s layer tree leaf hlayer htree hleaf nodes hnodes,
    ← raw_compress hash layer tree leaf nodes] at hr
  exact hr

theorem compressed_node (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hlayer : s.getReg .x10 = layer.setWidth 64) (htree : s.getReg .x11 = tree.setWidth 64)
    (hleaf : s.getReg .x13 = leaf.setWidth 64) :
    ShrincsBytes.unpack (node (compressed hash depth s)) =
      SLHDSA.wotsPkGen (ShrincsWotsSecurity.rawPrimitives hash) (seed s) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf 0 0) := by
  have hv := ShrincsSignWotsEndpoints.loop_values hash depth (seed s) layer tree leaf 35 0 _ (by decide)
    (ShrincsSignWotsEndpoints.initial_values hash depth s layer tree leaf hlayer htree hleaf)
  rw [SLHDSA.wotsPkGen_eq_tl, pk_address]
  exact compress_node hash depth (ShrincsSignLeafChains.result hash depth s) layer tree leaf
    hv.layerReg hv.treeReg hv.leafReg _
    (ShrincsSignCompressPayload.reference_payload hash depth s layer tree leaf hlayer htree hleaf)

theorem epilogue_node (s : MachineState) :
    node (ShrincsSignXmssEpilogue.epilogue.res.toState s) = node s := rfl

theorem result_node (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hlayer : s.getReg .x10 = layer.setWidth 64) (htree : s.getReg .x11 = tree.setWidth 64)
    (hleaf : s.getReg .x13 = leaf.setWidth 64) :
    ShrincsBytes.unpack (node (result hash depth s)) =
      SLHDSA.wotsPkGen (ShrincsWotsSecurity.rawPrimitives hash) (seed s) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf 0 0) :=
  (congrArg ShrincsBytes.unpack (epilogue_node (compressed hash depth s))).trans
    (compressed_node hash depth s layer tree leaf hlayer htree hleaf)

end ShrincsGolfCandidate.ShrincsSignLeafRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignLeafRefinement.result_node
