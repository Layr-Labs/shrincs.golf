import ShrincsGolfCandidate.ShrincsWotsChainContext
import ShrincsGolfCandidate.ShrincsWotsChainState
import ShrincsGolfCandidate.ShrincsWotsSecurity

/-! The compiled verifier computes every suffix of the reference WOTS chain. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainRefinement
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsChainContext (value)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

structure Context (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (chain : BitVec 6) (s : MachineState) : Prop where
  layerReg : s.getReg .x18 = layer.setWidth 64
  treeReg : s.getReg .x8 = tree.setWidth 64
  leafReg : s.getReg .x9 = leaf.setWidth 64
  chainReg : s.getReg .x19 = chain.setWidth 64

theorem next_context (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (i : Fin 15)
    (h : Context layer tree leaf chain s) (a : BitVec 256) :
    Context layer tree leaf chain (ShrincsWotsChainStep.next s i a) := by
  exact ⟨(ShrincsWotsChainPreserved.step_preserved s i a .x18 (by decide)).trans h.layerReg,
    (ShrincsWotsChainState.next_tree s i a).trans h.treeReg,
    (ShrincsWotsChainState.next_leaf s i a).trans h.leafReg,
    (ShrincsWotsChainPreserved.step_preserved s i a .x19 (by decide)).trans h.chainReg⟩

theorem answer_request (hash : Hash) (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (i : Fin 15) (h : Context layer tree leaf chain s) :
    ShrincsWotsChainLoop.answer hash s i = hash (ShrincsRawOracle.request
      (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes
          (ShrincsBoundedAddress.address layer tree 0 leaf chain (BitVec.ofNat 17 i.val)))
        [ShrincsBytes.unpack (value s)]))) := by
  have hs : (ShrincsWotsChainStep.start s i).getReg .x20 = (BitVec.ofNat 7 i.val).setWidth 64 := by
    change BitVec.ofNat 64 i.val = _
    fin_cases i <;> rfl
  have hq := ShrincsWotsChainContext.chain_query (ShrincsWotsChainStep.start s i)
    layer tree leaf chain (BitVec.ofNat 7 i.val) h.layerReg h.treeReg h.leafReg h.chainReg hs
  have hw : (BitVec.ofNat 7 i.val).setWidth 17 = BitVec.ofNat 17 i.val := by
    fin_cases i <;> rfl
  rw [hw] at hq
  exact congrArg hash hq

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

theorem first_step (hash : Hash) (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (i : Fin 15) (h : Context layer tree leaf chain s) :
    ShrincsBytes.unpack ((ShrincsWotsChainLoop.answer hash s i).extractLsb' 0 128) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf chain 0) (ShrincsBytes.unpack (value s)) i.val 1 := by
  rw [SLHDSA.chain_succ, SLHDSA.chain_zero, Nat.add_zero,
    step_address layer tree leaf chain i.val i.isLt,
    hash_step hash _ _ (ShrincsBoundedAddress.wots_address_key layer tree leaf chain (BitVec.ofNat 17 i.val)),
    answer_request hash s layer tree leaf chain i h]

theorem loop_value (hash : Hash) (n i : Nat) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hn : i+n ≤ 15) (h : Context layer tree leaf chain s) :
    ShrincsBytes.unpack (value (ShrincsWotsChainLoop.run hash n i s).state) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf chain 0) (ShrincsBytes.unpack (value s)) i n := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have hi : i < 15 := by omega
    simp only [ShrincsWotsChainLoop.run, dif_pos hi]
    rw [ih (i+1) (ShrincsWotsChainLoop.nextState hash s ⟨i, hi⟩) (by omega)
      (next_context s layer tree leaf chain ⟨i, hi⟩ h (ShrincsWotsChainLoop.answer hash s ⟨i, hi⟩)),
      ShrincsWotsChainLoop.nextState, ShrincsWotsChainContext.next_value,
      first_step hash s layer tree leaf chain ⟨i, hi⟩ h]
    simpa only [Nat.add_comm] using SLHDSA.chain_compose
      (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
      (ShrincsBoundedAddress.address layer tree 0 leaf chain 0) (ShrincsBytes.unpack (value s)) i 1 n

def node (s : MachineState) : Bytes 16 := s.getReg .x11 ++ s.getReg .x10

theorem run_node (hash : Hash) (n i : Nat) (s : MachineState) (hs : node s = value s) :
    node (ShrincsWotsChainLoop.run hash n i s).state =
      value (ShrincsWotsChainLoop.run hash n i s).state := by
  induction n generalizing i s with
  | zero => exact hs
  | succ n ih =>
    by_cases hi : i < 15
    · simp only [ShrincsWotsChainLoop.run, dif_pos hi]
      apply ih
      exact (ShrincsWotsChainState.next_node s ⟨i, hi⟩ _).trans
        (ShrincsWotsChainContext.next_value s ⟨i, hi⟩ _).symm
    · simp only [ShrincsWotsChainLoop.run, dif_neg hi]
      exact hs

theorem branch_context (s : MachineState) (d : Fin 16)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (h : Context layer tree leaf chain s) :
    Context layer tree leaf chain (ShrincsWotsChainExecution.branchState s d) := by
  constructor
  · fin_cases d <;> exact h.layerReg
  · fin_cases d <;> exact h.treeReg
  · fin_cases d <;> exact h.leafReg
  · fin_cases d <;> exact h.chainReg

theorem branch_value (s : MachineState) (d : Fin 16) :
    value (ShrincsWotsChainExecution.branchState s d) = value s := by fin_cases d <;> rfl

theorem body_value (hash : Hash) (s : MachineState) (d : Fin 16)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (h : Context layer tree leaf chain s) :
    ShrincsBytes.unpack (value (ShrincsWotsChainExecution.body hash s d).state) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf chain 0)
        (ShrincsBytes.unpack (value s)) d.val (15-d.val) := by
  have hd := d.isLt
  have hv := loop_value hash (15-d.val) d.val (ShrincsWotsChainExecution.branchState s d)
    layer tree leaf chain (by omega) (branch_context s d layer tree leaf chain h)
  rw [branch_value] at hv
  exact hv

end ShrincsGolfCandidate.ShrincsWotsChainRefinement
#print axioms ShrincsGolfCandidate.ShrincsWotsChainRefinement.loop_value
#print axioms ShrincsGolfCandidate.ShrincsWotsChainRefinement.body_value
