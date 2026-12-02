import ShrincsGolfCandidate.ShrincsSignWotsRootCompression
import ShrincsGolfCandidate.ShrincsWotsRecoveryRefinement
import ShrincsGolfCandidate.ShrincsLegacyWotsCompressQuery
import ShrincsGolfCandidate.ShrincsRvRebind
import ShrincsGolfCandidate.ShrincsWordAssembly
/-! The signing compression helper hashes the 35 recovered endpoints with the WOTS public-key address. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRootCompressionQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsRootCompression (frame)
open ShrincsWotsCompressQuery (mapped)
open ShrincsBoundedAddress (address addressBits)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

shrincs_block call := pathRun {} ShrincsMachine.signImage 7832 40 6152 ShrincsSignWotsRootCompression.entry

def sourceAddress (a : Word) : Word := if a.toNat < 16776288 then a-160 else a

def sourceMem (a : Word) : E := ((readMem {} ⟨none, sourceAddress a⟩ call.res.st.mem).getD
  (.ld (.c (sourceAddress a)), [])).1

def view (s : MachineState) : MachineState := ShrincsRvRebind.view call.res.st.regs.get sourceMem s

private def baseExpr (i : Fin 80) : E := ((readMem {} ⟨none, BitVec.ofNat 64 (16775640+8*i.val)⟩
  ShrincsLegacyWotsCompressHelper.frame.res.st.mem).getD (.c 0, [])).1

private theorem base_read (i : Fin 80) : readMem {} ⟨none, BitVec.ofNat 64 (16775640+8*i.val)⟩
    ShrincsLegacyWotsCompressHelper.frame.res.st.mem = some (baseExpr i, []) := by
  fin_cases i <;> shrincs_kernel_rfl

private theorem base_word (s : MachineState) (i : Fin 80) : (baseExpr i).eval s =
    (ShrincsWotsCompressQuery.query s).2.extractLsb' (64*i.val) 64 := by
  have hw := Result.toState_getMem_of_read ShrincsLegacyWotsCompressHelper.frame.res s (base_read i) (by simp [Oblig.all])
  exact hw.symm.trans (ShrincsLegacyWotsCompressQuery.frame_word s i)

private theorem frame_read (i : Fin 80) : readMem {} ⟨none, BitVec.ofNat 64 (16775480+8*i.val)⟩ frame.res.st.mem =
    some (ShrincsRvRebind.rebind call.res.st.regs.get sourceMem (baseExpr i), []) := by
  fin_cases i <;> shrincs_kernel_rfl

private theorem base_constant (i : Fin 80) : ShrincsRelocatedReads.constantReads (baseExpr i) = true := by
  fin_cases i <;> shrincs_kernel_rfl

private theorem frame_word (s : MachineState) (i : Fin 80) : (frame.res.toState s).getMem
    (BitVec.ofNat 64 (16775480+8*i.val)) = (ShrincsWotsCompressQuery.query (view s)).2.extractLsb' (64*i.val) 64 := by
  have hw := Result.toState_getMem_of_read frame.res s (frame_read i) (by simp [Oblig.all])
  exact hw.trans ((ShrincsRvRebind.eval_rebind call.res.st.regs.get sourceMem s (baseExpr i) (base_constant i)).trans
    (base_word (view s) i))

theorem frame_query (s : MachineState) : hashInput (frame.res.toState s) = ShrincsWotsCompressQuery.query (view s) := by
  have words : (frame.res.toState s).readWords 16775480 80 =
      List.ofFn (fun i : Fin 80 => (ShrincsWotsCompressQuery.query (view s)).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn (frame.res.toState s) 16775480 80).trans
      (congrArg List.ofFn (funext (frame_word s)))
  have h10 : (frame.res.toState s).getReg .x10 = 16775480 := rfl
  have h11 : (frame.res.toState s).getReg .x11 = 640 := rfl
  rw [hashInput_eq_words (frame.res.toState s) 9 h11 (by decide) (by rw [h10]; decide), h10, words]
  change (⟨9, BitVec.ofNat 5120 (wordsToNat _)⟩ : Query) = ShrincsWotsCompressQuery.query (view s)
  rw [ShrincsWordAssembly.word_slices (n := 80)]
  rfl

theorem node (s : MachineState) (i : Fin 35) :
    ShrincsWotsRecoveredEndpoints.node (view s) i = ShrincsWotsRecoveredEndpoints.node s i := by
  fin_cases i <;> rfl

theorem packed (s : MachineState) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64) (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsKeygenCompressFrame.packedAddress (mapped (view s)) = addressBits layer tree 1 leaf 0 0 := by
  have h : ShrincsKeygenCompressFrame.packedAddress (mapped (view s)) =
      ShrincsKeygenCompressFrame.packedAddress (mapped (ShrincsWotsCompressExecution.called s)) := rfl
  exact h.trans (ShrincsWotsRecoveryRefinement.compression_address s layer tree leaf hl ht hk)

theorem query (s : MachineState) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64) (hk : s.getReg .x9 = leaf.setWidth 64) :
    hashInput (frame.res.toState s) = ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
      (ShrincsRawOracle.addressBytes (address layer tree 1 leaf 0 0))
      (List.ofFn fun i : Fin 35 => ShrincsBytes.unpack (ShrincsWotsRecoveredEndpoints.node s i)))) := by
  have hp := ShrincsWotsRecoveryRefinement.payload_nodes (view s)
  simp only [node] at hp
  rw [frame_query, ShrincsKeygenCompressEncoding.compression_request _ (ShrincsBoundedAddress.address_fits _ _ _ _ _ _) _ _ hp,
    ShrincsBoundedAddress.compact_address, ShrincsWotsCompressQuery.query, ShrincsKeygenCompressFrame.compressQuery,
    packed s layer tree leaf hl ht hk]
  rfl

theorem value (hash : Hash) (s : MachineState) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64) (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack ((hash (hashInput (frame.res.toState s))).extractLsb' 0 128) =
      (ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed (address layer tree 1 leaf 0 0)
        (List.ofFn fun i : Fin 35 => ShrincsBytes.unpack (ShrincsWotsRecoveredEndpoints.node s i)) := by
  rw [query s layer tree leaf hl ht hk]
  exact (ShrincsWotsRecoveryRefinement.raw_compress hash layer tree leaf _).symm

end ShrincsGolfCandidate.ShrincsSignWotsRootCompressionQuery
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRootCompressionQuery.value
