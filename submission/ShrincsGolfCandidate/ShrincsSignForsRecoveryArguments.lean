import ShrincsGolfCandidate.ShrincsSignForsRecoveryIteration
import ShrincsGolfCandidate.ShrincsSignForsStoreMemory
import ShrincsGolfCandidate.ShrincsLegacyKeygenHashReturn
import ShrincsGolfCandidate.ShrincsRelocatedReads
import ShrincsGolfCandidate.ShrincsSignForsDecodeSelection
import ShrincsGolfCandidate.ShrincsForsAuthResult
/-! Leaf output, global index, and address fields at the signer’s recovery routine. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryArguments
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsRecoveryLeaf (frame returnFrame returned)
open ShrincsRelocatedReads
open ShrincsSignForsDecodeSelection (localIndex)
open ShrincsForsDecodedIndices (globalBits)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def indexWord (s : MachineState) (j : Fin 10) : Word :=
  ((s.getReg .x20 + (localIndex s j).signExtend 64).setWidth 32).signExtend 64

theorem global (s : MachineState) (j : Fin 10) (d : BitVec 256)
    (hb : s.getReg .x20 = BitVec.ofNat 64 (8192*j.val))
    (hl : localIndex s j = ShrincsForsIndices.indexBits d j) :
    indexWord s j = (globalBits d j).setWidth 64 := by
  rw [indexWord, hb, hl]
  exact ShrincsForsDecodedIndices.add_index_word j _ (ShrincsForsDecodedIndices.index_bound d j)

theorem low (s : MachineState) : (returnFrame.res.toState s).getReg .x10 = s.getMem 16775448#64 := by
  have he : returnFrame.res.st.regs.get .x10 = relocate 6128 ShrincsLegacyKeygenHashReturn.lowExpr.res := by shrincs_kernel_rfl
  rw [Result.toState_getReg, he, relocate_eval _ _ _ (by rfl)]
  have h := congrArg (fun e : E => e.eval (shifted s 6128)) ShrincsLegacyKeygenHashReturn.lowExpr
  exact h.symm.trans (ShrincsLegacyKeygenHashReturn.low_result (shifted s 6128))

theorem high (s : MachineState) : (returnFrame.res.toState s).getReg .x11 = s.getMem 16775456#64 := by
  have he : returnFrame.res.st.regs.get .x11 = relocate 6128 ShrincsLegacyKeygenHashReturn.highExpr.res := by shrincs_kernel_rfl
  rw [Result.toState_getReg, he, relocate_eval _ _ _ (by rfl)]
  have h := congrArg (fun e : E => e.eval (shifted s 6128)) ShrincsLegacyKeygenHashReturn.highExpr
  exact h.symm.trans (ShrincsLegacyKeygenHashReturn.high_result (shifted s 6128))

theorem node (j : Fin 10) (s : MachineState) (a : BitVec 256) :
    ShrincsForsAuthStep.currentNode (returned j s a) = a.extractLsb' 0 128 := by
  have hp : ((frame j).toState s).getReg .x12 = 16775448 := by fin_cases j <;> rfl
  unfold ShrincsForsAuthStep.currentNode returned
  rw [high,low]
  simp (disch := decide) only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hp,
    MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)

theorem low_memory (j : Fin 10) (s : MachineState) (a : BitVec 256) (p : Word) (hp : p.toNat < 6000) :
    (returned j s a).getMem p = s.getMem p := by
  have h1 := ShrincsForsAuthInputMemory.preserves_input returnFrame.res (by shrincs_eval)
  have h2 : ShrincsForsAuthInputMemory.stackWrites (frame j).st.mem = true := by fin_cases j <;> shrincs_eval
  exact (h1 _ p hp).trans ((ShrincsSignForsStoreMemory.hash_saved _ a p hp (by fin_cases j <;> rfl)).trans
    (ShrincsForsAuthInputMemory.preserves_input (frame j) h2 s p hp))

theorem returned_index (j : Fin 10) (s : MachineState) (a : BitVec 256) :
    (returned j s a).getReg .x14 = indexWord s j := by
  have hreg : (returned j s a).getReg .x14 = ((frame j).toState s).getReg .x19 := rfl
  rw [hreg]
  have hex : (frame j).st.regs.get .x19 = .bin (.w .add) (.reg .x20)
      (.un (.ld .w (4*(j.val%2))) (.ld (.c (BitVec.ofNat 64 (16776208+8*(j.val/2)))))) := by
    fin_cases j <;> rfl
  rw [Result.toState_getReg, hex, indexWord, ShrincsSignForsDecodeSelection.local_word]
  have slice (w : Word) (k : Nat) : w.extractLsb' k 32 = (w >>> k).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    rfl
  fin_cases j <;> norm_num [E.eval,BinOp.eval,UnOp.eval,wordResult,LoadKind.fromWord,
    extractWord32, ShrincsSignForsDecodeSelection.address, BitVec.setWidth_add, slice]

theorem fields (j : Fin 10) (s : MachineState) (a : BitVec 256) :
    (returned j s a).getReg .x7 = s.getReg .x9 ∧
    (returned j s a).getReg .x14 = indexWord s j ∧
    (returned j s a).getReg .x15 = 0 ∧
    (returned j s a).getReg .x16 = s.getReg .x8 ∧
    (returned j s a).getReg .x17 = 3 ∧
    (returned j s a).getReg .x8 = s.getReg .x8 ∧
    (returned j s a).getReg .x9 = s.getReg .x9 := by
  have h := returned_index j s a
  fin_cases j <;> exact ⟨rfl,h,rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignForsRecoveryArguments
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryArguments.node
