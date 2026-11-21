import ShrincsGolfCandidate.ShrincsSignPairValues
import ShrincsGolfCandidate.ShrincsSignPairContext
import ShrincsGolfCandidate.ShrincsSignLeafRefinement
/-! Functional correctness of each compiled signing parent hash. -/
namespace ShrincsGolfCandidate.ShrincsSignPairRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignPairExecution
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem address_key (layer : BitVec 3) (tree : BitVec 36) (field : BitVec 6) (index : BitVec 17) :
    ShrincsSha2.primitives.core.adrsToKey (ShrincsBoundedAddress.address layer tree 2 0 field index) =
      ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 2 0 field index) := by
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · have hl := layer.isLt
    have ht := tree.isLt
    have hf := field.isLt
    have hi := index.isLt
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

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem raw_pair (hash : Hash) (layer : BitVec 3) (tree : BitVec 36) (field : BitVec 6) (index : BitVec 17)
    (left right : ShrincsSha2.Node) :
    (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
      (ShrincsBoundedAddress.address layer tree 2 0 field index) left right =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed
          (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 2 0 field index))
          [left, right])))).extractLsb' 0 128) := by
  simp only [SLHDSA.Primitives.H, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers,
    ShrincsRawOracle.handler, simulateQ_map, simulateQ_HasQuery_query, id_map_apply,
    ShrincsRawOracle.output]
  rw [address_key]

theorem answer_request (hash : Hash) (s : MachineState) (depth : Fin 10)
    (layer : BitVec 3) (tree : BitVec 36) (field : BitVec 6) (index : BitVec 17)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hf : s.getReg .x23 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    answer hash depth s = hash (ShrincsRawOracle.request (.publicHash
      (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 2 0 field index))
        [ShrincsBytes.unpack (s.getReg .x19 ++ s.getReg .x22),
          ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)]))) := by
  unfold answer called
  rw [ShrincsSignPairContext.query depth s layer tree field index hlayer htree hf hi]
  exact evalWithAnswerFn_query _ _

theorem hashed_node (hash : Hash) (s : MachineState) (depth : Fin 10)
    (layer : BitVec 3) (tree : BitVec 36) (field : BitVec 6) (index : BitVec 17)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hf : s.getReg .x23 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    ShrincsBytes.unpack ((hashed hash depth s).getReg .x11 ++ (hashed hash depth s).getReg .x10) =
      (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 2 0 field index)
        (ShrincsBytes.unpack (s.getReg .x19 ++ s.getReg .x22))
        (ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)) := by
  unfold hashed
  rw [ShrincsSignPairValues.node, answer_request hash s depth layer tree field index hlayer htree hf hi, raw_pair]

/-- A compiled parent hash combines the two child nodes at the reference address. -/
theorem result_node (hash : Hash) (s : MachineState) (depth : Fin 10)
    (layer : BitVec 3) (tree : BitVec 36) (field : BitVec 6) (index : BitVec 17)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hf : s.getReg .x23 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    ShrincsBytes.unpack ((result hash depth s).getReg .x11 ++ (result hash depth s).getReg .x10) =
      (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 2 0 field index)
        (ShrincsBytes.unpack (s.getReg .x19 ++ s.getReg .x22))
        (ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)) :=
  (congrArg ShrincsBytes.unpack (ShrincsSignLeafRefinement.epilogue_node (hashed hash depth s))).trans
    (hashed_node hash s depth layer tree field index hlayer htree hf hi)
end ShrincsGolfCandidate.ShrincsSignPairRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignPairRefinement.result_node
