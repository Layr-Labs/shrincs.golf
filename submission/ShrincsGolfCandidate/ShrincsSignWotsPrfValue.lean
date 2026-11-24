import ShrincsGolfCandidate.ShrincsSignWotsPrfContext
import ShrincsGolfCandidate.ShrincsSignForsSelectedRefinement
import ShrincsGolfCandidate.ShrincsSignWotsSigningChain
/-! The compiled WOTS secret helper returns the addressed reference chain start. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsPrfValue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainResult (seed)
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private theorem returned_bits (s : MachineState) (a : BitVec 256) :
    (ShrincsSignWotsSecret.returned s a).getReg .x11 ++ (ShrincsSignWotsSecret.returned s a).getReg .x10 =
      a.extractLsb' 0 128 := by
  let t := writeHash (ShrincsSignWotsSecret.frame.res.toState s) a
  have same (u : MachineState) :
      (ShrincsSignWotsSecret.returnFrame.res.toState u).getReg .x11 =
        (ShrincsSignForsSecret.returnFrame.res.toState u).getReg .x11 ∧
      (ShrincsSignWotsSecret.returnFrame.res.toState u).getReg .x10 =
        (ShrincsSignForsSecret.returnFrame.res.toState u).getReg .x10 := ⟨rfl,rfl⟩
  exact (congrArg₂ BitVec.append (same t).1 (same t).2).trans
    (ShrincsSignForsSelectedValues.returned_node (ShrincsSignWotsSecret.frame.res.toState s) a rfl)

theorem value (hash : Hash) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hly : s.getReg .x18 = layer.setWidth 64) (hk : s.getReg .x22 = 5)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hc : s.getReg .x19 = chain.setWidth 64) :
    let t := ShrincsSignWotsSigningChain.secret hash s
    ShrincsBytes.unpack (t.getReg .x11 ++ t.getReg .x10) =
      (ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed (seed s)
        (ShrincsBoundedAddress.address layer tree 5 leaf chain 0) := by
  dsimp only [ShrincsSignWotsSigningChain.secret, ShrincsSignWotsSigningChain.secretAnswer]
  rw [returned_bits, ShrincsSignWotsPrfContext.query s layer tree leaf chain hly hk ht hl hc]
  rfl
end ShrincsGolfCandidate.ShrincsSignWotsPrfValue
#print axioms ShrincsGolfCandidate.ShrincsSignWotsPrfValue.value
