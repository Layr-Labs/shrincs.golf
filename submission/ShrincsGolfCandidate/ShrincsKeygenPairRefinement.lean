import ShrincsGolfCandidate.ShrincsKeygenPairQuery
import ShrincsGolfCandidate.ShrincsKeygenPairContext
import ShrincsGolfCandidate.ShrincsKeygenLeafRefinement
/-! Functional correctness of each compiled key-generation parent hash. -/
namespace ShrincsGolfCandidate.ShrincsKeygenPairRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenPairExecution
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem address_key (field : BitVec 6) (index : BitVec 17) :
    ShrincsSha2.primitives.core.adrsToKey (ShrincsKeygenEncoding.address 2 0 field index) =
      ShrincsRawOracle.addressBytes (ShrincsKeygenEncoding.address 2 0 field index) := by
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · have hf := field.isLt
    have hi := index.isLt
    simp [ShrincsKeygenEncoding.address, SLHDSA.Adrs.isCanonical, SLHDSA.Adrs.Fits,
      SLHDSA.AddrType.ofCode]
    omega
  · rfl
  · rfl

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem raw_pair (hash : Hash) (field : BitVec 6) (index : BitVec 17)
    (left right : ShrincsSha2.Node) :
    (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
      (ShrincsKeygenEncoding.address 2 0 field index) left right =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed
          (ShrincsRawOracle.addressBytes (ShrincsKeygenEncoding.address 2 0 field index))
          [left, right])))).extractLsb' 0 128) := by
  simp only [SLHDSA.Primitives.H, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers,
    ShrincsRawOracle.handler, simulateQ_map, simulateQ_HasQuery_query, id_map_apply,
    ShrincsRawOracle.output]
  rw [address_key]

theorem answer_request (hash : Hash) (s : MachineState) (height : Fin 9)
    (field : BitVec 6) (index : BitVec 17)
    (hf : s.getReg .x21 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    answer hash height s = hash (ShrincsRawOracle.request (.publicHash
      (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsKeygenEncoding.address 2 0 field index))
        [ShrincsBytes.unpack (s.getReg .x9 ++ s.getReg .x20),
          ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)]))) := by
  unfold answer called
  rw [ShrincsKeygenPairQuery.frame_query, ShrincsKeygenPairContext.pair_request s height field index hf hi]
  exact evalWithAnswerFn_query _ _

theorem hashed_node (hash : Hash) (s : MachineState) (height : Fin 9)
    (field : BitVec 6) (index : BitVec 17)
    (hf : s.getReg .x21 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    ShrincsBytes.unpack ((hashed hash height s).getReg .x11 ++ (hashed hash height s).getReg .x10) =
      (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 2 0 field index)
        (ShrincsBytes.unpack (s.getReg .x9 ++ s.getReg .x20))
        (ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)) := by
  unfold hashed
  rw [ShrincsKeygenHashReturn.pair_node, answer_request hash s height field index hf hi, raw_pair]

/-- A compiled parent hash combines the two child nodes at the reference address. -/
theorem result_node (hash : Hash) (s : MachineState) (height : Fin 9)
    (field : BitVec 6) (index : BitVec 17)
    (hf : s.getReg .x21 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    ShrincsBytes.unpack ((result hash height s).getReg .x11 ++ (result hash height s).getReg .x10) =
      (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 2 0 field index)
        (ShrincsBytes.unpack (s.getReg .x9 ++ s.getReg .x20))
        (ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)) :=
  (congrArg ShrincsBytes.unpack (ShrincsKeygenLeafRefinement.epilogue_node (hashed hash height s))).trans
    (hashed_node hash s height field index hf hi)
end ShrincsGolfCandidate.ShrincsKeygenPairRefinement
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairRefinement.result_node
