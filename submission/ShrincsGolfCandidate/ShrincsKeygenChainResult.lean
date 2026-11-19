import ShrincsGolfCandidate.ShrincsKeygenChainRefinement

/-! The complete key-generation chain returns the specified WOTS public-key endpoint. -/
namespace ShrincsGolfCandidate.ShrincsKeygenChainResult
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenChainState (value)
open ShrincsKeygenChainRefinement (Context)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem saved_leaf (s : MachineState) (a : BitVec 256)
    (hout : s.getReg .x12 = 16769320#64) :
    (writeHash s a).getMem 16769992#64 = s.getMem 16769992#64 := by
  simp only [writeHash, hout, MachineState.getMem_setPC, MachineState.writeWords]
  change ((((s.setMem 16769320#64 (a.extractLsb' 0 64)).setMem 16769328#64
    (a.extractLsb' 64 64)).setMem 16769336#64 (a.extractLsb' 128 64)).setMem
    16769344#64 (a.extractLsb' 192 64)).getMem 16769992#64 = _
  simp (disch := decide) only [MachineState.getMem_setMem_ne]

theorem secret_leaf (s : MachineState) (a : BitVec 256) :
    (ShrincsKeygenLeafHash.returned s a).getReg .x8 = s.getReg .x8 := by
  have hr : readMem {} ⟨none, 16769992⟩ ShrincsKeygenLeafHash.frame.res.st.mem =
      some (.reg .x8, []) := by rfl
  have hm := Result.toState_getMem_of_read ShrincsKeygenLeafHash.frame.res s hr
    (by simp [Oblig.all])
  have hret (t : MachineState) :
      (ShrincsKeygenLeafHash.returnNode.res.toState t).getReg .x8 = t.getMem 16769992#64 := rfl
  exact (hret _).trans ((saved_leaf (ShrincsKeygenLeafHash.frame.res.toState s) a rfl).trans hm)

theorem start_leaf (hash : Hash) (s : MachineState) :
    (ShrincsKeygenChainExecution.chainStart hash s).getReg .x8 = s.getReg .x8 := by
  have hsetup (t : MachineState) : (ShrincsKeygenFirstChain.setup.res.toState t).getReg .x8 =
      t.getReg .x8 := rfl
  have hcall : (ShrincsKeygenChainExecution.callSecret.res.toState s).getReg .x8 = s.getReg .x8 := rfl
  exact (hsetup (ShrincsKeygenChainExecution.secretResult hash s)).trans
    ((secret_leaf (ShrincsKeygenChainExecution.callSecret.res.toState s)
      (ShrincsKeygenChainExecution.secretAnswer hash s)).trans hcall)

theorem initial_context (hash : Hash) (s : MachineState) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64)
    (hchain : s.getReg .x9 = chain.setWidth 64) :
    Context leaf chain 0 (ShrincsKeygenChainExecution.chainStart hash s) := by
  have hl := ShrincsKeygenChainExecution.start_preserved hash s ⟨1, by decide⟩
  have hc := ShrincsKeygenChainExecution.start_preserved hash s ⟨0, by decide⟩
  change (ShrincsKeygenChainExecution.chainStart hash s).getReg .x18 = s.getReg .x18 at hl
  change (ShrincsKeygenChainExecution.chainStart hash s).getReg .x9 = s.getReg .x9 at hc
  exact ⟨hl.trans hlayer, (start_leaf hash s).trans hleaf, hc.trans hchain, rfl⟩

theorem secret_request (hash : Hash) (s : MachineState) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64)
    (hchain : s.getReg .x9 = chain.setWidth 64) (hkind : s.getReg .x19 = 5) :
    ShrincsKeygenChainExecution.secretAnswer hash s = hash (ShrincsRawOracle.request
      (.prf ShrincsMachine.publicSeed (ShrincsBytes.unpack (s.getMem 136#64 ++ s.getMem 128#64))
        (ShrincsKeygenEncoding.address 5 leaf chain 0))) := by
  unfold ShrincsKeygenChainExecution.secretAnswer
  rw [ShrincsKeygenSecretQuery.frame_query,
    ShrincsKeygenQueryContext.secret_query s leaf chain hlayer hleaf hchain hkind]
  exact evalWithAnswerFn_query _ _

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

theorem initial_value (hash : Hash) (s : MachineState) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64)
    (hchain : s.getReg .x9 = chain.setWidth 64) (hkind : s.getReg .x19 = 5) :
    ShrincsBytes.unpack (value (ShrincsKeygenChainExecution.chainStart hash s)) =
      (ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed
        (ShrincsBytes.unpack (s.getMem 136#64 ++ s.getMem 128#64))
        (ShrincsKeygenEncoding.address 5 leaf chain 0) := by
  rw [ShrincsKeygenChainState.initial_value,
    secret_request hash s leaf chain hlayer hleaf hchain hkind]
  simp only [ShrincsWotsSecurity.rawPrimitives, ShrincsFullOracle.FixedAnswer.primitives,
    ShrincsRawOracle.answers, ShrincsRawOracle.handler, simulateQ_map,
    simulateQ_HasQuery_query, id_map_apply, ShrincsRawOracle.output]

theorem next_registers (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (ShrincsKeygenChainStep.next s i a).getReg .x11 ++
      (ShrincsKeygenChainStep.next s i a).getReg .x10 = value (ShrincsKeygenChainStep.next s i a) := by
  rw [ShrincsKeygenChainState.next_value]
  have hr (t : MachineState) :
      ((ShrincsKeygenChainStep.advance i).toState t).getReg .x11 ++
        ((ShrincsKeygenChainStep.advance i).toState t).getReg .x10 =
          t.getReg .x11 ++ t.getReg .x10 := by fin_cases i <;> rfl
  exact (hr (ShrincsKeygenChainStep.returned s a)).trans
    (ShrincsKeygenHashReturn.chain_node (ShrincsKeygenChainStep.callHash.res.toState s) a)

theorem loop_registers (hash : Hash) (n i : Nat) (s : MachineState)
    (hn : 0 < n) (hfit : i+n ≤ 15) :
    (ShrincsKeygenChainLoop.run hash n i s).getReg .x11 ++
      (ShrincsKeygenChainLoop.run hash n i s).getReg .x10 =
        value (ShrincsKeygenChainLoop.run hash n i s) := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 15 := by omega
    rw [ShrincsKeygenChainLoop.run, dif_pos hi]
    cases n with
    | zero => exact next_registers s ⟨i, hi⟩ _
    | succ n => exact ih (i+1) _ (by omega) (by omega)

/-- The returned node is the endpoint of the fifteen hash steps starting at
its secret PRF value, for every hash function and caller seed. -/
theorem endpoint (hash : Hash) (s : MachineState) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64)
    (hchain : s.getReg .x9 = chain.setWidth 64) (hkind : s.getReg .x19 = 5) :
    ShrincsBytes.unpack ((ShrincsKeygenChainExecution.result hash s).getReg .x11 ++
      (ShrincsKeygenChainExecution.result hash s).getReg .x10) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 0 leaf chain 0)
        ((ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed
          (ShrincsBytes.unpack (s.getMem 136#64 ++ s.getMem 128#64))
          (ShrincsKeygenEncoding.address 5 leaf chain 0)) 0 15 := by
  unfold ShrincsKeygenChainExecution.result
  have hr := loop_registers hash 15 0 (ShrincsKeygenChainExecution.chainStart hash s)
    (by decide) (by decide)
  have hc := ShrincsKeygenChainRefinement.loop_value hash 15 0
    (ShrincsKeygenChainExecution.chainStart hash s) leaf chain (by decide)
    (initial_context hash s leaf chain hlayer hleaf hchain)
  have hi := initial_value hash s leaf chain hlayer hleaf hchain hkind
  exact (congrArg ShrincsBytes.unpack hr).trans (hc.trans
    (congrArg (fun x => SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash)
      ShrincsMachine.publicSeed (ShrincsKeygenEncoding.address 0 leaf chain 0) x 0 15) hi))

end ShrincsGolfCandidate.ShrincsKeygenChainResult
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainResult.endpoint
