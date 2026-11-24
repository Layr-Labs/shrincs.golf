import ShrincsGolfCandidate.ShrincsSignWotsPublicContext
import ShrincsGolfCandidate.ShrincsSignWotsChainLoop
import ShrincsGolfCandidate.ShrincsSignForsSelectedRefinement
/-! A compiled WOTS public step returns and stores its addressed F value. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsPublicValue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsPublicContext (current)
open ShrincsSignWotsChainStep (afterHash next advance)
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def outputBits (s : MachineState) : Bytes 16 := s.getReg .x11 ++ s.getReg .x10

theorem returned (s : MachineState) (a : BitVec 256) : outputBits (afterHash s a) = a.extractLsb' 0 128 := by
  let t := writeHash (ShrincsSignWotsChainHash.frame.res.toState s) a
  have same (u : MachineState) :
      (ShrincsSignWotsChainHash.returnFrame.res.toState u).getReg .x11 =
        (ShrincsSignForsSecret.returnFrame.res.toState u).getReg .x11 ∧
      (ShrincsSignWotsChainHash.returnFrame.res.toState u).getReg .x10 =
        (ShrincsSignForsSecret.returnFrame.res.toState u).getReg .x10 := ⟨rfl,rfl⟩
  exact (congrArg₂ BitVec.append (same t).1 (same t).2).trans
    (ShrincsSignForsSelectedValues.returned_node (ShrincsSignWotsChainHash.frame.res.toState s) a rfl)

theorem advance_value (s : MachineState) (hsp : s.getReg .x2 = 16776128#64) :
    current (advance.res.toState s) = outputBits s := by
  have low : (advance.res.toState s).getMem (s.getReg .x2+968) = s.getReg .x10 := by
    have hr : readMem {} ⟨some (.reg .x2),968⟩ advance.res.st.mem = some (.reg .x10, []) := rfl
    exact Result.toState_getMem_of_read _ s hr (by simp [Oblig.all])
  have high : (advance.res.toState s).getMem (s.getReg .x2+976) = s.getReg .x11 := by
    have hr : readMem {} ⟨some (.reg .x2),976⟩ advance.res.st.mem = some (.reg .x11, []) := rfl
    exact Result.toState_getMem_of_read _ s hr (by simp [Oblig.all])
  rw [hsp] at low high
  exact congrArg₂ BitVec.append high low

theorem next_bits (s : MachineState) (a : BitVec 256) : current (next s a) = a.extractLsb' 0 128 :=
  (advance_value (afterHash s a) (ShrincsSignWotsChainHash.returned_stack s a)).trans (returned s a)

theorem output_current (s : MachineState) (a : BitVec 256) : outputBits (next s a) = current (next s a) := by
  have adv (t : MachineState) : outputBits (advance.res.toState t) = outputBits t := rfl
  exact (adv (afterHash s a)).trans ((returned s a).trans (next_bits s a).symm)

private theorem id_map {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem raw_step (hash : Hash) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (k : BitVec 17) (node : ShrincsSha2.Node) :
    let adrs := ShrincsBoundedAddress.address layer tree 0 leaf chain k
    (ShrincsWotsSecurity.rawPrimitives hash).F ShrincsMachine.publicSeed adrs node =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed (ShrincsRawOracle.addressBytes adrs) [node])))).extractLsb' 0 128) := by
  simp only [SLHDSA.Primitives.F, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers, ShrincsRawOracle.handler,
    simulateQ_map, simulateQ_HasQuery_query, id_map, ShrincsRawOracle.output]
  rw [ShrincsBoundedAddress.wots_address_key]

theorem step (hash : Hash) (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (k : BitVec 17)
    (hly : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hl : s.getReg .x9 = leaf.setWidth 64) (hc : s.getReg .x19 = chain.setWidth 64)
    (hs : s.getReg .x25 = k.setWidth 64) :
    ShrincsBytes.unpack (current (ShrincsSignWotsChainLoop.nextState hash s)) =
      (ShrincsWotsSecurity.rawPrimitives hash).F ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf chain k) (ShrincsBytes.unpack (current s)) := by
  unfold ShrincsSignWotsChainLoop.nextState ShrincsSignWotsChainLoop.answer ShrincsSignWotsChainStep.query
  rw [next_bits, ShrincsSignWotsPublicContext.query s layer tree leaf chain k hly ht hl hc hs]
  exact (raw_step hash layer tree leaf chain k _).symm
end ShrincsGolfCandidate.ShrincsSignWotsPublicValue
#print axioms ShrincsGolfCandidate.ShrincsSignWotsPublicValue.step
