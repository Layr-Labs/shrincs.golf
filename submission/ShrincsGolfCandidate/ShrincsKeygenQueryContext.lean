import ShrincsGolfCandidate.ShrincsKeygenSecretQuery
import ShrincsGolfCandidate.ShrincsKeygenChainQuery
import ShrincsGolfCandidate.ShrincsKeygenEncoding
import ShrincsGolfCandidate.ShrincsKeygenChainExecution

/-! Key-generation caller fields select the intended WOTS secret and chain. -/
namespace ShrincsGolfCandidate.ShrincsKeygenQueryContext
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

shrincs_expr secret0 :=
  ((readMem {} ⟨none, 16770008⟩ ShrincsKeygenChainExecution.callSecret.res.st.mem).getD (.c 0, [])).1

private theorem secret_word0 (s : MachineState) :
    (ShrincsKeygenChainExecution.callSecret.res.toState s).getMem 16770008#64 = secret0.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenChainExecution.callSecret.res s
    (show readMem {} ⟨none, 16770008⟩ ShrincsKeygenChainExecution.callSecret.res.st.mem =
      some (secret0.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) secret0)
    (by simp [Oblig.all])

shrincs_expr secret1 :=
  ((readMem {} ⟨none, 16770016⟩ ShrincsKeygenChainExecution.callSecret.res.st.mem).getD (.c 0, [])).1

private theorem secret_word1 (s : MachineState) :
    (ShrincsKeygenChainExecution.callSecret.res.toState s).getMem 16770016#64 = secret1.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenChainExecution.callSecret.res s
    (show readMem {} ⟨none, 16770016⟩ ShrincsKeygenChainExecution.callSecret.res.st.mem =
      some (secret1.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) secret1)
    (by simp [Oblig.all])

shrincs_expr secret2 :=
  ((readMem {} ⟨none, 16770024⟩ ShrincsKeygenChainExecution.callSecret.res.st.mem).getD (.c 0, [])).1

private theorem secret_word2 (s : MachineState) :
    (ShrincsKeygenChainExecution.callSecret.res.toState s).getMem 16770024#64 = secret2.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenChainExecution.callSecret.res s
    (show readMem {} ⟨none, 16770024⟩ ShrincsKeygenChainExecution.callSecret.res.st.mem =
      some (secret2.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) secret2)
    (by simp [Oblig.all])

shrincs_expr secret3 :=
  ((readMem {} ⟨none, 16770032⟩ ShrincsKeygenChainExecution.callSecret.res.st.mem).getD (.c 0, [])).1

private theorem secret_word3 (s : MachineState) :
    (ShrincsKeygenChainExecution.callSecret.res.toState s).getMem 16770032#64 = secret3.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenChainExecution.callSecret.res s
    (show readMem {} ⟨none, 16770032⟩ ShrincsKeygenChainExecution.callSecret.res.st.mem =
      some (secret3.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) secret3)
    (by simp [Oblig.all])

theorem secret_address (s : MachineState) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64)
    (hchain : s.getReg .x9 = chain.setWidth 64) (hkind : s.getReg .x19 = 5) :
    ShrincsKeygenSecretQuery.packedAddress (ShrincsKeygenChainExecution.callSecret.res.toState s) =
      ShrincsKeygenEncoding.addressBits 5 leaf chain 0 := by
  rw [ShrincsKeygenSecretQuery.packedAddress, secret_word0, secret_word1,
    secret_word2, secret_word3]
  norm_num [ShrincsKeygenSecretQuery.low32, ShrincsKeygenSecretQuery.high32,
    secret0.res, secret1.res, secret2.res, secret3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    hlayer, hleaf, hchain, hkind, ShrincsKeygenEncoding.addressBits]
  simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

shrincs_expr chain0 :=
  ((readMem {} ⟨none, 16770616⟩ ShrincsKeygenChainStep.callHash.res.st.mem).getD (.c 0, [])).1

private theorem chain_word0 (s : MachineState) :
    (ShrincsKeygenChainStep.callHash.res.toState s).getMem 16770616#64 = chain0.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenChainStep.callHash.res s
    (show readMem {} ⟨none, 16770616⟩ ShrincsKeygenChainStep.callHash.res.st.mem =
      some (chain0.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) chain0)
    (by simp [Oblig.all])

shrincs_expr chain1 :=
  ((readMem {} ⟨none, 16770624⟩ ShrincsKeygenChainStep.callHash.res.st.mem).getD (.c 0, [])).1

private theorem chain_word1 (s : MachineState) :
    (ShrincsKeygenChainStep.callHash.res.toState s).getMem 16770624#64 = chain1.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenChainStep.callHash.res s
    (show readMem {} ⟨none, 16770624⟩ ShrincsKeygenChainStep.callHash.res.st.mem =
      some (chain1.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) chain1)
    (by simp [Oblig.all])

shrincs_expr chain2 :=
  ((readMem {} ⟨none, 16770632⟩ ShrincsKeygenChainStep.callHash.res.st.mem).getD (.c 0, [])).1

private theorem chain_word2 (s : MachineState) :
    (ShrincsKeygenChainStep.callHash.res.toState s).getMem 16770632#64 = chain2.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenChainStep.callHash.res s
    (show readMem {} ⟨none, 16770632⟩ ShrincsKeygenChainStep.callHash.res.st.mem =
      some (chain2.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) chain2)
    (by simp [Oblig.all])

shrincs_expr chain3 :=
  ((readMem {} ⟨none, 16770640⟩ ShrincsKeygenChainStep.callHash.res.st.mem).getD (.c 0, [])).1

private theorem chain_word3 (s : MachineState) :
    (ShrincsKeygenChainStep.callHash.res.toState s).getMem 16770640#64 = chain3.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenChainStep.callHash.res s
    (show readMem {} ⟨none, 16770640⟩ ShrincsKeygenChainStep.callHash.res.st.mem =
      some (chain3.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) chain3)
    (by simp [Oblig.all])

theorem chain_address (s : MachineState) (leaf : BitVec 9) (chain : BitVec 6) (step : BitVec 17)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64)
    (hchain : s.getReg .x9 = chain.setWidth 64) (hstep : s.getReg .x23 = step.setWidth 64) :
    ShrincsKeygenChainQuery.packedAddress (ShrincsKeygenChainStep.callHash.res.toState s) =
      ShrincsKeygenEncoding.addressBits 0 leaf chain step := by
  rw [ShrincsKeygenChainQuery.packedAddress, chain_word0, chain_word1,
    chain_word2, chain_word3]
  norm_num [ShrincsKeygenChainQuery.low32, ShrincsKeygenChainQuery.high32,
    chain0.res, chain1.res, chain2.res, chain3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    hlayer, hleaf, hchain, hstep, ShrincsKeygenEncoding.addressBits]
  simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem secret_input (s : MachineState) (i : Fin 2) :
    (ShrincsKeygenChainExecution.callSecret.res.toState s).getMem
      (BitVec.ofNat 64 (128+8*i.val)) = s.getMem (BitVec.ofNat 64 (128+8*i.val)) := by
  have hr : readMem {} ⟨none, BitVec.ofNat 64 (128+8*i.val)⟩
      ShrincsKeygenChainExecution.callSecret.res.st.mem =
      some (.ld (.c (BitVec.ofNat 64 (128+8*i.val))), []) := by fin_cases i <;> rfl
  exact Result.toState_getMem_of_read _ s hr (by simp [Oblig.all])

theorem secret_query (s : MachineState) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64)
    (hchain : s.getReg .x9 = chain.setWidth 64) (hkind : s.getReg .x19 = 5) :
    ShrincsKeygenSecretQuery.secretQuery (ShrincsKeygenChainExecution.callSecret.res.toState s) =
      ShrincsRawOracle.request (.prf ShrincsMachine.publicSeed
        (ShrincsBytes.unpack (s.getMem 136#64 ++ s.getMem 128#64))
        (ShrincsKeygenEncoding.address 5 leaf chain 0)) := by
  rw [ShrincsKeygenEncoding.wots_secret_request, ShrincsKeygenSecretQuery.secretQuery,
    secret_address s leaf chain hlayer hleaf hchain hkind]
  have h0 := secret_input s ⟨0, by decide⟩
  have h1 := secret_input s ⟨1, by decide⟩
  change (ShrincsKeygenChainExecution.callSecret.res.toState s).getMem 128#64 = s.getMem 128#64 at h0
  change (ShrincsKeygenChainExecution.callSecret.res.toState s).getMem 136#64 = s.getMem 136#64 at h1
  rw [h0, h1]

theorem chain_input (s : MachineState) (i : Fin 2) :
    (ShrincsKeygenChainStep.callHash.res.toState s).getMem
      (BitVec.ofNat 64 (16770600+8*i.val)) = s.getMem (BitVec.ofNat 64 (16770600+8*i.val)) := by
  have hr : readMem {} ⟨none, BitVec.ofNat 64 (16770600+8*i.val)⟩
      ShrincsKeygenChainStep.callHash.res.st.mem =
      some (.ld (.c (BitVec.ofNat 64 (16770600+8*i.val))), []) := by fin_cases i <;> rfl
  exact Result.toState_getMem_of_read _ s hr (by simp [Oblig.all])

theorem chain_query (s : MachineState) (leaf : BitVec 9) (chain : BitVec 6) (step : BitVec 17)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64)
    (hchain : s.getReg .x9 = chain.setWidth 64) (hstep : s.getReg .x23 = step.setWidth 64) :
    ShrincsKeygenChainQuery.chainQuery (ShrincsKeygenChainStep.callHash.res.toState s) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsKeygenEncoding.address 0 leaf chain step))
        [ShrincsBytes.unpack (s.getMem 16770608#64 ++ s.getMem 16770600#64)])) := by
  rw [ShrincsKeygenEncoding.wots_chain_request, ShrincsKeygenChainQuery.chainQuery,
    chain_address s leaf chain step hlayer hleaf hchain hstep]
  have h0 := chain_input s ⟨0, by decide⟩
  have h1 := chain_input s ⟨1, by decide⟩
  change (ShrincsKeygenChainStep.callHash.res.toState s).getMem 16770600#64 = s.getMem 16770600#64 at h0
  change (ShrincsKeygenChainStep.callHash.res.toState s).getMem 16770608#64 = s.getMem 16770608#64 at h1
  rw [h0, h1]

end ShrincsGolfCandidate.ShrincsKeygenQueryContext
#print axioms ShrincsGolfCandidate.ShrincsKeygenQueryContext.secret_query
#print axioms ShrincsGolfCandidate.ShrincsKeygenQueryContext.chain_address

#print axioms ShrincsGolfCandidate.ShrincsKeygenQueryContext.chain_query
