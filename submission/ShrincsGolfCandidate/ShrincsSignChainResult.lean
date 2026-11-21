import ShrincsGolfCandidate.ShrincsSignChainRefinement
import ShrincsGolfCandidate.ShrincsSignSecretContext
import ShrincsGolfCandidate.ShrincsSignChainExecution

/-! Complete WOTS public-key endpoint generation in the compiled signer. -/
namespace ShrincsGolfCandidate.ShrincsSignChainResult
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainContext (value)
open ShrincsSignChainRefinement (Context node)
open ShrincsSignChainExecution (chainStart secretResult secretAnswer result)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def seed (s : MachineState) : ShrincsSha2.Node :=
  ShrincsBytes.unpack (s.getMem 136#64 ++ s.getMem 128#64)

theorem initial_context (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (hchain : s.getReg .x19 = chain.setWidth 64) :
    Context layer tree leaf chain 0 (chainStart hash depth s) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · have hp := ShrincsSignChainExecution.start_preserved hash depth s (⟨2, by decide⟩ : Fin 8)
    change (chainStart hash depth s).getReg .x18 = s.getReg .x18 at hp
    exact hp.trans hlayer
  · have hp := ShrincsSignChainExecution.start_preserved hash depth s (⟨1, by decide⟩ : Fin 8)
    change (chainStart hash depth s).getReg .x9 = s.getReg .x9 at hp
    exact hp.trans htree
  · have hp := ShrincsSignChainExecution.start_preserved hash depth s (⟨0, by decide⟩ : Fin 8)
    change (chainStart hash depth s).getReg .x8 = s.getReg .x8 at hp
    exact hp.trans hleaf
  · have hp := ShrincsSignChainExecution.start_preserved hash depth s (⟨3, by decide⟩ : Fin 8)
    change (chainStart hash depth s).getReg .x19 = s.getReg .x19 at hp
    exact hp.trans hchain

theorem secret_request (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (hchain : s.getReg .x19 = chain.setWidth 64)
    (hkind : s.getReg .x20 = 5) :
    secretAnswer hash depth s = hash (ShrincsRawOracle.request
      (.prf ShrincsMachine.publicSeed (seed s) (ShrincsBoundedAddress.address layer tree 5 leaf chain 0))) := by
  unfold secretAnswer
  rw [ShrincsSignSecretContext.query depth s layer tree leaf chain hlayer htree hleaf hchain hkind]
  exact evalWithAnswerFn_query _ _

theorem setup_value (depth : Fin 10) (s : MachineState)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (ShrincsSignSecretHelper.stack depth)) :
    value depth (ShrincsSignChainExecution.setup.res.toState s) = node s := by
  have hm : value depth (ShrincsSignChainExecution.setup.res.toState s) =
      value depth (ShrincsSignChainStep.advance.res.toState s) := rfl
  exact hm.trans (ShrincsSignChainValues.advance_node depth s hsp)

theorem initial_bits (hash : Hash) (depth : Fin 10) (s : MachineState) :
    value depth (chainStart hash depth s) = (secretAnswer hash depth s).extractLsb' 0 128 :=
  (setup_value depth (secretResult hash depth s) (ShrincsSignChainExecution.secret_stack hash depth s)).trans
    (ShrincsSignSecretReturn.node depth ((ShrincsSignSecretCall.callHash depth).toState s)
      (secretAnswer hash depth s))

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

theorem initial_value (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (hchain : s.getReg .x19 = chain.setWidth 64)
    (hkind : s.getReg .x20 = 5) :
    ShrincsBytes.unpack (value depth (chainStart hash depth s)) =
      (ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed (seed s)
        (ShrincsBoundedAddress.address layer tree 5 leaf chain 0) := by
  rw [initial_bits, secret_request hash depth s layer tree leaf chain hlayer htree hleaf hchain hkind]
  simp only [ShrincsWotsSecurity.rawPrimitives, ShrincsFullOracle.FixedAnswer.primitives,
    ShrincsRawOracle.answers, ShrincsRawOracle.handler, simulateQ_map,
    simulateQ_HasQuery_query, id_map_apply, ShrincsRawOracle.output]

/-- For every bounded address, the signer returns exactly its fifteen-step WOTS endpoint. -/
theorem endpoint (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (hchain : s.getReg .x19 = chain.setWidth 64)
    (hkind : s.getReg .x20 = 5) :
    ShrincsBytes.unpack (node (result hash depth s)) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf chain 0)
        ((ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed (seed s)
          (ShrincsBoundedAddress.address layer tree 5 leaf chain 0)) 0 15 := by
  have hr := ShrincsSignChainRefinement.loop_registers hash depth 15 0 (chainStart hash depth s)
    (by decide) (by decide)
  have hc := ShrincsSignChainRefinement.loop_value hash depth 15 0 (chainStart hash depth s)
    layer tree leaf chain (by decide)
    (initial_context hash depth s layer tree leaf chain hlayer htree hleaf hchain)
  have hi := initial_value hash depth s layer tree leaf chain hlayer htree hleaf hchain hkind
  exact (congrArg ShrincsBytes.unpack hr).trans (hc.trans
    (congrArg (fun x => SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash)
      ShrincsMachine.publicSeed (ShrincsBoundedAddress.address layer tree 0 leaf chain 0) x 0 15) hi))

end ShrincsGolfCandidate.ShrincsSignChainResult
#print axioms ShrincsGolfCandidate.ShrincsSignChainResult.endpoint
