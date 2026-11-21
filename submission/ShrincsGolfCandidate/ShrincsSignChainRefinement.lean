import ShrincsGolfCandidate.ShrincsSignChainValues
import ShrincsGolfCandidate.ShrincsSignChainPreserved
import ShrincsGolfCandidate.ShrincsWotsSecurity

/-! The compiled signer's WOTS chain loop agrees with the functional chain. -/
namespace ShrincsGolfCandidate.ShrincsSignChainRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainContext (value)
open ShrincsSignChainLoop (run answer)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

structure Context (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (chain : BitVec 6) (i : Nat) (s : MachineState) : Prop where
  layerReg : s.getReg .x18 = layer.setWidth 64
  treeReg : s.getReg .x9 = tree.setWidth 64
  leafReg : s.getReg .x8 = leaf.setWidth 64
  chainReg : s.getReg .x19 = chain.setWidth 64
  counter : s.getReg .x24 = BitVec.ofNat 64 i

theorem next_context (depth : Fin 10) (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (i : Fin 15) (h : Context layer tree leaf chain i.val s)
    (a : BitVec 256) :
    Context layer tree leaf chain (i.val+1) (ShrincsSignChainStep.next depth s a) := by
  refine ⟨?_, ?_, ?_, ?_, ShrincsSignChainStep.next_counter depth s a i h.counter⟩
  · have hp := ShrincsSignChainPreserved.step_preserved depth s a (⟨2, by decide⟩ : Fin 8)
    change (ShrincsSignChainStep.next depth s a).getReg .x18 = s.getReg .x18 at hp
    exact hp.trans h.layerReg
  · have hp := ShrincsSignChainPreserved.step_preserved depth s a (⟨1, by decide⟩ : Fin 8)
    change (ShrincsSignChainStep.next depth s a).getReg .x9 = s.getReg .x9 at hp
    exact hp.trans h.treeReg
  · have hp := ShrincsSignChainPreserved.step_preserved depth s a (⟨0, by decide⟩ : Fin 8)
    change (ShrincsSignChainStep.next depth s a).getReg .x8 = s.getReg .x8 at hp
    exact hp.trans h.leafReg
  · have hp := ShrincsSignChainPreserved.step_preserved depth s a (⟨3, by decide⟩ : Fin 8)
    change (ShrincsSignChainStep.next depth s a).getReg .x19 = s.getReg .x19 at hp
    exact hp.trans h.chainReg

theorem answer_request (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (i : Fin 15) (h : Context layer tree leaf chain i.val s) :
    answer hash depth s = hash (ShrincsRawOracle.request (.publicHash
      (.thash ShrincsMachine.publicSeed (ShrincsRawOracle.addressBytes
        (ShrincsBoundedAddress.address layer tree 0 leaf chain (BitVec.ofNat 17 i.val)))
        [ShrincsBytes.unpack (value depth s)]))) := by
  have hs : s.getReg .x24 = (BitVec.ofNat 17 i.val).setWidth 64 := by
    rw [h.counter]
    fin_cases i <;> rfl
  unfold answer
  rw [ShrincsSignChainContext.query depth s layer tree leaf chain (BitVec.ofNat 17 i.val)
    h.layerReg h.treeReg h.leafReg h.chainReg hs]
  exact evalWithAnswerFn_query _ _

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem hash_step (hash : Hash) (adrs : SLHDSA.Adrs) (x : Bytes 16)
    (hk : ShrincsSha2.primitives.core.adrsToKey adrs = ShrincsRawOracle.addressBytes adrs) :
    (ShrincsWotsSecurity.rawPrimitives hash).F ShrincsMachine.publicSeed adrs (ShrincsBytes.unpack x) =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed (ShrincsRawOracle.addressBytes adrs)
          [ShrincsBytes.unpack x])))).extractLsb' 0 128) := by
  simp only [SLHDSA.Primitives.F, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers,
    ShrincsRawOracle.handler, simulateQ_map, simulateQ_HasQuery_query, id_map_apply,
    ShrincsRawOracle.output]
  rw [hk]

private theorem step_address (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (i : Nat) (hi : i < 15) :
    (ShrincsBoundedAddress.address layer tree 0 leaf chain 0).setHashAddress i =
      ShrincsBoundedAddress.address layer tree 0 leaf chain (BitVec.ofNat 17 i) := by
  have hm : i % 131072 = i := Nat.mod_eq_of_lt (by omega)
  simp [ShrincsBoundedAddress.address, SLHDSA.Adrs.setHashAddress, BitVec.toNat_ofNat, hm]

theorem first_step (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (i : Fin 15) (h : Context layer tree leaf chain i.val s) :
    ShrincsBytes.unpack ((answer hash depth s).extractLsb' 0 128) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf chain 0)
        (ShrincsBytes.unpack (value depth s)) i.val 1 := by
  rw [SLHDSA.chain_succ, SLHDSA.chain_zero, Nat.add_zero,
    step_address layer tree leaf chain i.val i.isLt,
    hash_step hash _ _ (ShrincsBoundedAddress.wots_address_key layer tree leaf chain (BitVec.ofNat 17 i.val)),
    answer_request hash depth s layer tree leaf chain i h]

theorem loop_value (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hn : i+n ≤ 15) (h : Context layer tree leaf chain i s) :
    ShrincsBytes.unpack (value depth (run hash depth n i s)) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf chain 0) (ShrincsBytes.unpack (value depth s)) i n := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have hi : i < 15 := by omega
    rw [run, if_pos hi,
      ih (i+1) (ShrincsSignChainStep.next depth s (answer hash depth s)) (by omega)
        (next_context depth s layer tree leaf chain ⟨i, hi⟩ h (answer hash depth s)),
      ShrincsSignChainValues.next_value, first_step hash depth s layer tree leaf chain ⟨i, hi⟩ h]
    simpa only [Nat.add_comm] using SLHDSA.chain_compose
      (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
      (ShrincsBoundedAddress.address layer tree 0 leaf chain 0) (ShrincsBytes.unpack (value depth s)) i 1 n

def node (s : MachineState) : Bytes 16 := s.getReg .x11 ++ s.getReg .x10

theorem next_registers (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    node (ShrincsSignChainStep.next depth s a) = value depth (ShrincsSignChainStep.next depth s a) := by
  have hr (t : MachineState) : node (ShrincsSignChainStep.advance.res.toState t) = node t := rfl
  exact ((hr _).trans (ShrincsSignChainValues.node depth
    ((ShrincsSignChainCall.callHash depth).toState s) a)).trans
    (ShrincsSignChainValues.next_value depth s a).symm

theorem loop_registers (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState)
    (hn : 0 < n) (hfit : i+n ≤ 15) :
    node (run hash depth n i s) = value depth (run hash depth n i s) := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 15 := by omega
    rw [run, if_pos hi]
    cases n with
    | zero => exact next_registers depth s _
    | succ n => exact ih (i+1) _ (by omega) (by omega)

end ShrincsGolfCandidate.ShrincsSignChainRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignChainRefinement.loop_value
#print axioms ShrincsGolfCandidate.ShrincsSignChainRefinement.loop_registers
