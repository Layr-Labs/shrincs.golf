import ShrincsGolfCandidate.ShrincsSignForsRootCompression
import ShrincsGolfCandidate.ShrincsForsCompression
import ShrincsGolfCandidate.ShrincsLegacyForsRootsFrame
import ShrincsGolfCandidate.ShrincsForsRefinement
import ShrincsGolfCandidate.ShrincsRvRebind
import ShrincsGolfCandidate.ShrincsWordAssembly
/-! The signing compression helper hashes the ten recovered roots with the FORS public-key address. -/
namespace ShrincsGolfCandidate.ShrincsSignForsCompressionQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsRootCompression (frame)
open ShrincsForsRootsFrame (rootsQuery)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

shrincs_block call := pathRun {} ShrincsMachine.signImage 7832 40 6048 ShrincsSignForsRootCompression.entry

def sourceAddress (a : Word) : Word := if a.toNat < 16776288 then a-160 else a

def sourceMem (a : Word) : E := ((readMem {} ⟨none, sourceAddress a⟩ call.res.st.mem).getD
  (.ld (.c (sourceAddress a)), [])).1

def view (s : MachineState) : MachineState := ShrincsRvRebind.view call.res.st.regs.get sourceMem s

private def baseExpr (i : Fin 24) : E := ((readMem {} ⟨none, BitVec.ofNat 64 (16775640+8*i.val)⟩
  ShrincsLegacyForsRootsHelper.frame.res.st.mem).getD (.c 0, [])).1

private theorem base_read (i : Fin 24) : readMem {} ⟨none, BitVec.ofNat 64 (16775640+8*i.val)⟩
    ShrincsLegacyForsRootsHelper.frame.res.st.mem = some (baseExpr i, []) := by
  fin_cases i <;> shrincs_kernel_rfl

private theorem base_word (s : MachineState) (i : Fin 24) : (baseExpr i).eval s =
    (rootsQuery s).2.extractLsb' (64*i.val) 64 := by
  have hw := Result.toState_getMem_of_read ShrincsLegacyForsRootsHelper.frame.res s (base_read i) (by simp [Oblig.all])
  exact hw.symm.trans (ShrincsLegacyForsRootsFrame.frame_word s i)

private theorem frame_read (i : Fin 24) : readMem {} ⟨none, BitVec.ofNat 64 (16775480+8*i.val)⟩ frame.res.st.mem =
    some (ShrincsRvRebind.rebind call.res.st.regs.get sourceMem (baseExpr i), []) := by
  fin_cases i <;> shrincs_kernel_rfl

private theorem base_constant (i : Fin 24) : ShrincsRelocatedReads.constantReads (baseExpr i) = true := by
  fin_cases i <;> shrincs_kernel_rfl

private theorem frame_word (s : MachineState) (i : Fin 24) : (frame.res.toState s).getMem
    (BitVec.ofNat 64 (16775480+8*i.val)) = (rootsQuery (view s)).2.extractLsb' (64*i.val) 64 := by
  have hw := Result.toState_getMem_of_read frame.res s (frame_read i) (by simp [Oblig.all])
  exact hw.trans ((ShrincsRvRebind.eval_rebind call.res.st.regs.get sourceMem s (baseExpr i) (base_constant i)).trans
    (base_word (view s) i))

theorem frame_query (s : MachineState) : hashInput (frame.res.toState s) = rootsQuery (view s) := by
  have words : (frame.res.toState s).readWords 16775480 24 =
      List.ofFn (fun i : Fin 24 => (rootsQuery (view s)).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn (frame.res.toState s) 16775480 24).trans
      (congrArg List.ofFn (funext (frame_word s)))
  have h10 : (frame.res.toState s).getReg .x10 = 16775480 := rfl
  have h11 : (frame.res.toState s).getReg .x11 = 192 := rfl
  rw [hashInput_eq_words (frame.res.toState s) 2 h11 (by decide) (by rw [h10]; decide), h10, words]
  change (⟨2, BitVec.ofNat 1536 (wordsToNat _)⟩ : Query) = rootsQuery (view s)
  rw [ShrincsWordAssembly.word_slices (n := 24)]
  rfl

theorem node (s : MachineState) (i : Fin 10) : ShrincsForsCompression.node (view s) i = ShrincsForsCompression.node s i := by
  fin_cases i <;> rfl

theorem packed (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsForsRootsFrame.packedAddress (view s) = ShrincsBoundedAddress.addressBits 0 tree 4 leaf 0 0 := by
  have h : ShrincsForsRootsFrame.packedAddress (view s) =
      ShrincsForsRootsFrame.packedAddress (ShrincsForsCompression.called s) := by rfl
  exact h.trans (ShrincsForsCompression.packed_address s tree leaf ht hl)

theorem query (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64) :
    hashInput (frame.res.toState s) = ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
      (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address 0 tree 4 leaf 0 0))
      (List.ofFn fun i : Fin 10 => ShrincsBytes.unpack (ShrincsForsCompression.node s i)))) := by
  have hp := ShrincsForsCompression.payload_nodes (view s)
  simp only [node] at hp
  rw [frame_query, ShrincsForsCompression.compression_request _ (ShrincsBoundedAddress.address_fits _ _ _ _ _ _) _ _ hp,
    ShrincsBoundedAddress.compact_address, ShrincsForsCompression.query_payload, packed s tree leaf ht hl]

theorem value (hash : Hash) (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack ((hash (hashInput (frame.res.toState s))).extractLsb' 0 128) =
    (ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed
      (ShrincsBoundedAddress.address 0 tree 4 leaf 0 0)
      (List.ofFn fun i : Fin 10 => ShrincsBytes.unpack (ShrincsForsCompression.node s i)) := by
  rw [query s tree leaf ht hl]
  exact (ShrincsForsRefinement.public_compress hash tree leaf _).symm
end ShrincsGolfCandidate.ShrincsSignForsCompressionQuery
#print axioms ShrincsGolfCandidate.ShrincsSignForsCompressionQuery.value
