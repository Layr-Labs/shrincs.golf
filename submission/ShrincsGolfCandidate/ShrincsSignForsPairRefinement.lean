import ShrincsGolfCandidate.ShrincsSignForsReturnValues
import ShrincsGolfCandidate.ShrincsSignForsPairContext
import ShrincsGolfCandidate.ShrincsSignForsLeafRefinement
/-! Functional correctness of each compiled signing FORS parent hash. -/
namespace ShrincsGolfCandidate.ShrincsSignForsPairRefinement
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsPair
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem address_key (tree : BitVec 36) (leaf : BitVec 9) (field : BitVec 6) (index : BitVec 19) :
    ShrincsSha2.primitives.core.adrsToKey (ShrincsBoundedAddress.address19 0 tree 3 leaf field index) =
      ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address19 0 tree 3 leaf field index) := by
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · have ht := tree.isLt
    have hl := leaf.isLt
    have hf := field.isLt
    have hi := index.isLt
    simp [ShrincsBoundedAddress.address19, SLHDSA.Adrs.isCanonical, SLHDSA.Adrs.Fits,
      SLHDSA.AddrType.ofCode]
    omega
  · rfl
  · have ht := tree.isLt
    simp only [ShrincsBoundedAddress.address19, SLHDSA.Adrs.Fits]
    norm_num
    omega

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem raw_pair (hash : Hash) (tree : BitVec 36) (leaf : BitVec 9) (field : BitVec 6) (index : BitVec 19)
    (left right : ShrincsSha2.Node) :
    (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
      (ShrincsBoundedAddress.address19 0 tree 3 leaf field index) left right =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed
          (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address19 0 tree 3 leaf field index))
          [left, right])))).extractLsb' 0 128) := by
  simp only [SLHDSA.Primitives.H, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers,
    ShrincsRawOracle.handler, simulateQ_map, simulateQ_HasQuery_query, id_map_apply,
    ShrincsRawOracle.output]
  rw [address_key]

theorem answer_request (hash : Hash) (s : MachineState) (depth : Fin 16)
    (tree : BitVec 36) (leaf : BitVec 9) (field : BitVec 6) (index : BitVec 19)
    (htree : s.getReg .x18 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hf : s.getReg .x23 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    answer hash depth s = hash (ShrincsRawOracle.request (.publicHash
      (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address19 0 tree 3 leaf field index))
        [ShrincsBytes.unpack (s.getReg .x19 ++ s.getReg .x22),
          ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)]))) := by
  unfold answer
  rw [ShrincsSignForsPairContext.query depth s tree leaf field index htree hleaf hf hi]
  exact evalWithAnswerFn_query _ _

/-- A compiled FORS parent combines both child nodes at the reference address. -/
theorem result_node (hash : Hash) (s : MachineState) (depth : Fin 16)
    (tree : BitVec 36) (leaf : BitVec 9) (field : BitVec 6) (index : BitVec 19)
    (htree : s.getReg .x18 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hf : s.getReg .x23 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    ShrincsBytes.unpack ((result hash depth s).getReg .x11 ++ (result hash depth s).getReg .x10) =
      (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address19 0 tree 3 leaf field index)
        (ShrincsBytes.unpack (s.getReg .x19 ++ s.getReg .x22))
        (ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)) := by
  have hv := congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v)
    (ShrincsSignForsReturnValues.pair_node hash depth s)
  have ha := congrArg (fun a : BitVec 256 => ShrincsBytes.unpack (n := 16) (a.extractLsb' 0 128))
    (answer_request hash s depth tree leaf field index htree hleaf hf hi)
  rw [raw_pair]
  exact hv.trans ha
end ShrincsGolfCandidate.ShrincsSignForsPairRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignForsPairRefinement.result_node
