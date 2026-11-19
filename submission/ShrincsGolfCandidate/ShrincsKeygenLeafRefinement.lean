import ShrincsGolfCandidate.ShrincsKeygenCompressQuery
import ShrincsGolfCandidate.ShrincsKeygenCompressContext
import ShrincsGolfCandidate.ShrincsKeygenCompressPayload
import ShrincsGolfCandidate.ShrincsKeygenHashReturn

/-! Functional correctness of the compiled key-generation WOTS leaf. -/
namespace ShrincsGolfCandidate.ShrincsKeygenLeafRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenLeafExecution ShrincsKeygenWotsEndpoints
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem address_key (leaf : BitVec 9) :
    ShrincsSha2.primitives.core.adrsToKey (ShrincsKeygenEncoding.address 1 leaf 0 0) =
      ShrincsRawOracle.addressBytes (ShrincsKeygenEncoding.address 1 leaf 0 0) := by
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · have hl := leaf.isLt
    simp [ShrincsKeygenEncoding.address, SLHDSA.Adrs.isCanonical, SLHDSA.Adrs.Fits,
      SLHDSA.AddrType.ofCode]
    omega
  · rfl
  · rfl

private theorem pk_address (leaf : BitVec 9) :
    SLHDSA.wotsPkAdrs (ShrincsKeygenEncoding.address 0 leaf 0 0) =
      ShrincsKeygenEncoding.address 1 leaf 0 0 := by
  simp [SLHDSA.wotsPkAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
    SLHDSA.Adrs.getKeyPairAddress, ShrincsKeygenEncoding.address, SLHDSA.AddrType.toCode]

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem raw_compress (hash : Hash) (leaf : BitVec 9) (nodes : List ShrincsSha2.Node) :
    (ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed
      (ShrincsKeygenEncoding.address 1 leaf 0 0) nodes =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed
          (ShrincsRawOracle.addressBytes (ShrincsKeygenEncoding.address 1 leaf 0 0)) nodes)))).extractLsb' 0 128) := by
  simp only [SLHDSA.Primitives.Tl, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers,
    ShrincsRawOracle.handler, simulateQ_map, simulateQ_HasQuery_query, id_map_apply,
    ShrincsRawOracle.output]
  rw [address_key]

theorem compress_answer (hash : Hash) (s : MachineState) (leaf : BitVec 9)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64)
    (nodes : List ShrincsSha2.Node)
    (hnodes : nodes.flatMap Vector.toList =
      (ShrincsBytes.unpack (ShrincsKeygenCompressFrame.payload s)).toList) :
    compressAnswer hash s = hash (ShrincsRawOracle.request (.publicHash
      (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsKeygenEncoding.address 1 leaf 0 0)) nodes))) := by
  unfold compressAnswer
  rw [ShrincsKeygenCompressQuery.frame_query,
    ShrincsKeygenCompressContext.compression_request s leaf hlayer hleaf nodes hnodes]
  exact evalWithAnswerFn_query _ _

theorem compress_node (hash : Hash) (s : MachineState) (leaf : BitVec 9)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64)
    (nodes : List ShrincsSha2.Node)
    (hnodes : nodes.flatMap Vector.toList =
      (ShrincsBytes.unpack (ShrincsKeygenCompressFrame.payload s)).toList) :
    ShrincsBytes.unpack ((compressResult hash s).getReg .x11 ++ (compressResult hash s).getReg .x10) =
      (ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 1 leaf 0 0) nodes := by
  unfold compressResult
  rw [ShrincsKeygenHashReturn.compress_node, compress_answer hash s leaf hlayer hleaf nodes hnodes,
    raw_compress]

theorem compressed_node (hash : Hash) (s : MachineState) (leaf : BitVec 9)
    (hl : s.getReg .x11 = leaf.setWidth 64) :
    ShrincsBytes.unpack ((compressed hash s).getReg .x11 ++ (compressed hash s).getReg .x10) =
      SLHDSA.wotsPkGen (ShrincsWotsSecurity.rawPrimitives hash) (seed s) ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 0 leaf 0 0) := by
  have hv := loop_values hash (seed s) leaf 35 0 _ (by decide) (initial_values hash s leaf hl)
  rw [SLHDSA.wotsPkGen_eq_tl, pk_address]
  exact compress_node hash (chains hash s) leaf hv.machine.layer hv.leafReg _
    (ShrincsKeygenCompressPayload.reference_payload hash s leaf hl)

theorem epilogue_node (s : MachineState) :
    (epilogue.res.toState s).getReg .x11 ++ (epilogue.res.toState s).getReg .x10 =
      s.getReg .x11 ++ s.getReg .x10 := rfl

/-- A compiled key-generation leaf returns the reference WOTS public key. -/
theorem result_node (hash : Hash) (s : MachineState) (leaf : BitVec 9)
    (hl : s.getReg .x11 = leaf.setWidth 64) :
    ShrincsBytes.unpack ((result hash s).getReg .x11 ++ (result hash s).getReg .x10) =
      SLHDSA.wotsPkGen (ShrincsWotsSecurity.rawPrimitives hash) (seed s) ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 0 leaf 0 0) :=
  (congrArg ShrincsBytes.unpack (epilogue_node (compressed hash s))).trans (compressed_node hash s leaf hl)
end ShrincsGolfCandidate.ShrincsKeygenLeafRefinement
#print axioms ShrincsGolfCandidate.ShrincsKeygenLeafRefinement.result_node
