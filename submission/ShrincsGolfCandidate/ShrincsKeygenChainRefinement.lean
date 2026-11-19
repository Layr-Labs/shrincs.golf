import ShrincsGolfCandidate.ShrincsKeygenChainState
import ShrincsGolfCandidate.ShrincsWotsSecurity

/-! Each key-generation WOTS loop computes the reference chain under the same hash. -/
namespace ShrincsGolfCandidate.ShrincsKeygenChainRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenChainState (value)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

structure Context (leaf : BitVec 9) (chain : BitVec 6) (i : Nat) (s : MachineState) : Prop where
  layer : s.getReg .x18 = 4
  leafReg : s.getReg .x8 = leaf.setWidth 64
  chainReg : s.getReg .x9 = chain.setWidth 64
  stepReg : s.getReg .x23 = BitVec.ofNat 64 i

theorem next_context (s : MachineState) (leaf : BitVec 9) (chain : BitVec 6)
    (i : Fin 15) (h : Context leaf chain i.val s) (a : BitVec 256) :
    Context leaf chain (i.val+1) (ShrincsKeygenChainStep.next s i a) := by
  have hl := ShrincsKeygenChainPreserved.step_preserved s i a ⟨1, by decide⟩
  have hc := ShrincsKeygenChainPreserved.step_preserved s i a ⟨0, by decide⟩
  change (ShrincsKeygenChainStep.next s i a).getReg .x18 = s.getReg .x18 at hl
  change (ShrincsKeygenChainStep.next s i a).getReg .x9 = s.getReg .x9 at hc
  exact ⟨hl.trans h.layer, (ShrincsKeygenChainState.next_leaf s i a).trans h.leafReg,
    hc.trans h.chainReg, ShrincsKeygenChainStep.next_counter s i a⟩

theorem answer_request (hash : Hash) (s : MachineState) (leaf : BitVec 9) (chain : BitVec 6)
    (i : Nat) (hi : i < 15) (h : Context leaf chain i s) :
    ShrincsKeygenChainLoop.answer hash s = hash (ShrincsRawOracle.request
      (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsKeygenEncoding.address 0 leaf chain (BitVec.ofNat 17 i)))
        [ShrincsBytes.unpack (value s)]))) := by
  have hs : s.getReg .x23 = (BitVec.ofNat 17 i).setWidth 64 := by
    rw [h.stepReg]
    interval_cases i <;> rfl
  have hq := ShrincsKeygenQueryContext.chain_query s leaf chain (BitVec.ofNat 17 i)
    h.layer h.leafReg h.chainReg hs
  unfold ShrincsKeygenChainLoop.answer
  rw [ShrincsKeygenChainQuery.frame_query, hq]
  exact evalWithAnswerFn_query _ _

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem address_key (leaf : BitVec 9) (chain : BitVec 6) (step : BitVec 17) :
    ShrincsSha2.primitives.core.adrsToKey (ShrincsKeygenEncoding.address 0 leaf chain step) =
      ShrincsRawOracle.addressBytes (ShrincsKeygenEncoding.address 0 leaf chain step) := by
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · have hl := leaf.isLt
    have hc := chain.isLt
    have hs := step.isLt
    simp [ShrincsKeygenEncoding.address, SLHDSA.Adrs.isCanonical, SLHDSA.Adrs.Fits,
      SLHDSA.AddrType.ofCode]
    omega
  · rfl
  · rfl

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

private theorem step_address (leaf : BitVec 9) (chain : BitVec 6) (i : Nat) (hi : i < 15) :
    (ShrincsKeygenEncoding.address 0 leaf chain 0).setHashAddress i =
      ShrincsKeygenEncoding.address 0 leaf chain (BitVec.ofNat 17 i) := by
  have hm : i % 131072 = i := Nat.mod_eq_of_lt (by omega)
  simp [ShrincsKeygenEncoding.address, SLHDSA.Adrs.setHashAddress, BitVec.toNat_ofNat, hm]

theorem first_step (hash : Hash) (s : MachineState) (leaf : BitVec 9) (chain : BitVec 6)
    (i : Nat) (hi : i < 15) (h : Context leaf chain i s) :
    ShrincsBytes.unpack ((ShrincsKeygenChainLoop.answer hash s).extractLsb' 0 128) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 0 leaf chain 0) (ShrincsBytes.unpack (value s)) i 1 := by
  rw [SLHDSA.chain_succ, SLHDSA.chain_zero, Nat.add_zero, step_address leaf chain i hi,
    hash_step hash _ _ (address_key leaf chain (BitVec.ofNat 17 i)),
    answer_request hash s leaf chain i hi h]

/-- This covers every prefix and suffix of the fifteen-step chain, with all
intermediate hash responses arbitrary. -/
theorem loop_value (hash : Hash) (n i : Nat) (s : MachineState)
    (leaf : BitVec 9) (chain : BitVec 6) (hn : i+n ≤ 15) (h : Context leaf chain i s) :
    ShrincsBytes.unpack (value (ShrincsKeygenChainLoop.run hash n i s)) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 0 leaf chain 0) (ShrincsBytes.unpack (value s)) i n := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have hi : i < 15 := by omega
    rw [ShrincsKeygenChainLoop.run, dif_pos hi]
    rw [ih (i+1) _ (by omega) (next_context s leaf chain ⟨i, hi⟩ h _),
      ShrincsKeygenChainState.next_value, first_step hash s leaf chain i hi h]
    simpa only [Nat.add_comm] using SLHDSA.chain_compose
      (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
      (ShrincsKeygenEncoding.address 0 leaf chain 0) (ShrincsBytes.unpack (value s)) i 1 n

end ShrincsGolfCandidate.ShrincsKeygenChainRefinement
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainRefinement.loop_value
