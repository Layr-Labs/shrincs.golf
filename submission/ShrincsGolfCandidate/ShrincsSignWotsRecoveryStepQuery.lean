import ShrincsGolfCandidate.ShrincsSignWotsPublicContext
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainHash
import ShrincsGolfCandidate.ShrincsWotsCompressQuery
/-! Both compiled WOTS chain callers encode the same F query after moving the address scratch. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryStepQuery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsPublicContext (current)
open ShrincsSignWotsRecoveryChainHash (frame)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def mapping (a : Word) : Word := if 16776344 ≤ a.toNat ∧ a.toNat < 16776376 then a+720 else a

def view (s : MachineState) := ShrincsMappedReads.state mapping s

private def expr (i : Fin 8) : E := ((readMem {} ⟨none, BitVec.ofNat 64 (16775480+8*i.val)⟩
  ShrincsSignWotsChainHash.frame.res.st.mem).getD (.c 0, [])).1

private theorem base_read (i : Fin 8) : readMem {} ⟨none, BitVec.ofNat 64 (16775480+8*i.val)⟩
    ShrincsSignWotsChainHash.frame.res.st.mem = some (expr i, []) := by fin_cases i <;> shrincs_kernel_rfl

private theorem frame_read (i : Fin 8) : readMem {} ⟨none, BitVec.ofNat 64 (16775480+8*i.val)⟩
    frame.res.st.mem = some (ShrincsMappedReads.rename mapping (expr i), []) := by fin_cases i <;> shrincs_kernel_rfl

private theorem constant_reads (i : Fin 8) : ShrincsRelocatedReads.constantReads (expr i) = true := by
  fin_cases i <;> shrincs_kernel_rfl

private theorem word (s : MachineState) (i : Fin 8) : (frame.res.toState s).getMem (BitVec.ofNat 64 (16775480+8*i.val)) =
    (ShrincsSignWotsPublicQuery.chainQuery (view s)).2.extractLsb' (64*i.val) 64 := by
  have hw := Result.toState_getMem_of_read frame.res s (frame_read i) (by simp [Oblig.all])
  have hb := Result.toState_getMem_of_read ShrincsSignWotsChainHash.frame.res (view s) (base_read i) (by simp [Oblig.all])
  exact hw.trans ((ShrincsMappedReads.rename_eval _ s mapping (constant_reads i)).trans
    (hb.symm.trans (ShrincsSignWotsPublicQuery.frame_word (view s) i)))

theorem same (s : MachineState) : hashInput (frame.res.toState s) =
    hashInput (ShrincsSignWotsChainHash.frame.res.toState (view s)) := by
  rw [ShrincsSignWotsPublicQuery.frame_query]
  have words : (frame.res.toState s).readWords 16775480 8 = List.ofFn (fun i : Fin 8 =>
      (ShrincsSignWotsPublicQuery.chainQuery (view s)).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn (frame.res.toState s) 16775480 8).trans (congrArg List.ofFn (funext (word s)))
  have h10 : (frame.res.toState s).getReg .x10 = 16775480 := rfl
  rw [hashInput_eq_words (frame.res.toState s) 0 rfl (by decide) (by rw [h10]; decide), h10, words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = _
  rw [ShrincsWordAssembly.word_slices (n := 8)]
  rfl

theorem query (s : MachineState) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (chain : BitVec 6) (step : BitVec 17) (hly : s.getReg .x18 = layer.setWidth 64)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hc : s.getReg .x19 = chain.setWidth 64) (hs : s.getReg .x25 = step.setWidth 64) :
    hashInput (frame.res.toState s) = ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
      (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 0 leaf chain step))
      [ShrincsBytes.unpack (current s)])) := (same s).trans (ShrincsSignWotsPublicContext.query (view s) _ _ _ _ _ hly ht hl hc hs)
end ShrincsGolfCandidate.ShrincsSignWotsRecoveryStepQuery
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryStepQuery.query
