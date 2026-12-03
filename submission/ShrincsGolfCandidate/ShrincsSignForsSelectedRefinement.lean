import ShrincsGolfCandidate.ShrincsSignForsSelectedContext
import ShrincsGolfCandidate.ShrincsSignForsSelectedValues
import ShrincsGolfCandidate.ShrincsSignChainResult
/-! The selected-secret helper returns the reference FORS PRF value. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSelectedRefinement
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainResult (seed)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def answer (hash : Hash) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput (ShrincsSignForsSecret.frame.res.toState s)))

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem raw_secret (hash : Hash) (sk : ShrincsSha2.Node)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19) :
    (ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed sk
      (ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index) =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.prf ShrincsMachine.publicSeed sk
        (ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index)))).extractLsb' 0 128) := by
  simp only [ShrincsWotsSecurity.rawPrimitives, ShrincsFullOracle.FixedAnswer.primitives,
    ShrincsRawOracle.answers, ShrincsRawOracle.handler, simulateQ_map,
    simulateQ_HasQuery_query, id_map_apply, ShrincsRawOracle.output]

theorem answer_request (hash : Hash) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (htree : s.getReg .x8 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hi : s.getReg .x27 = index.setWidth 64) :
    answer hash s = hash (ShrincsRawOracle.request (.prf ShrincsMachine.publicSeed (seed s)
      (ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index))) := by
  unfold answer
  rw [ShrincsSignForsSelectedContext.query s tree leaf index htree hleaf hi]
  exact evalWithAnswerFn_query _ _

theorem returned_secret (hash : Hash) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (htree : s.getReg .x8 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hi : s.getReg .x27 = index.setWidth 64) :
    ShrincsBytes.unpack ((ShrincsSignForsSecret.returned s (answer hash s)).getReg .x11 ++
      (ShrincsSignForsSecret.returned s (answer hash s)).getReg .x10) =
      (ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed (seed s)
        (ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index) := by
  have hv := congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v)
    (ShrincsSignForsSelectedValues.node s (answer hash s))
  have ha := congrArg (fun a : BitVec 256 => ShrincsBytes.unpack (n := 16) (a.extractLsb' 0 128))
    (answer_request hash s tree leaf index htree hleaf hi)
  rw [raw_secret]
  exact hv.trans ha
end ShrincsGolfCandidate.ShrincsSignForsSelectedRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignForsSelectedRefinement.returned_secret
