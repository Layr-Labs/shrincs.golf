import ShrincsGolfCandidate.ShrincsSignForsCompressionMessage
import ShrincsGolfCandidate.ShrincsForsLoaded
import ShrincsGolfCandidate.ShrincsSignLayerNext
import ShrincsGolfCandidate.ShrincsHypertreePosition
/-! The signer enters and advances the digest-derived XMSS position and next-layer message. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerPositionValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsHypertreePosition (Position)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

structure Registers (pos : Position) (s : MachineState) : Prop where
  layer : s.getReg .x18 = BitVec.ofNat 64 pos.layer.val
  tree : s.getReg .x8 = BitVec.ofNat 64 pos.tree.val
  leaf : s.getReg .x9 = BitVec.ofNat 64 pos.leaf.val

private theorem returned_tree (s : MachineState) (a : BitVec 256) :
    (ShrincsSignForsRootCompression.returned s a).getReg .x8 = s.getReg .x8 := by
  let f := ShrincsSignForsRootCompression.frame.res.toState s
  have hr (u : MachineState) : (ShrincsSignForsRootCompression.returnFrame.res.toState u).getReg .x8 = u.getMem 16776120#64 := rfl
  have h : (writeHash f a).getMem 16776120#64 = f.getMem 16776120#64 := by
    have hout : f.getReg .x12 = 16775448 := rfl
    simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hout]
    change (((f.setMem 16775448#64 (a.extractLsb' 0 64)).setMem 16775456#64 (a.extractLsb' 64 64)).setMem
      16775464#64 (a.extractLsb' 128 64) |>.setMem 16775472#64 (a.extractLsb' 192 64)).getMem 16776120#64 = _
    simp (disch := decide) only [MachineState.getMem_setMem_ne]
  have h8 : f.getMem 16776120#64 = s.getReg .x8 := by
    apply Result.toState_getMem_of_read ShrincsSignForsRootCompression.frame.res s
      (cfg := {}) (k := ⟨none,16776120#64⟩) (e := .reg .x8) (os := []) (by shrincs_kernel_rfl) (by simp [Oblig.all])
  exact (hr (writeHash f a)).trans (h.trans h8)

theorem first (s : MachineState) (a : BitVec 256) (d : BitVec 256)
    (ht : s.getReg .x8 = (ShrincsForsLoaded.treeBits d).setWidth 64)
    (hl : s.getReg .x9 = (ShrincsForsLoaded.leafBits d).setWidth 64) :
    Registers (SLHDSA.LayerPosition.initial ShrincsSha2.validated (ShrincsForsRefinement.digestParts d))
      (ShrincsSignForsRootCompression.returned s a) := by
  refine ⟨rfl,(returned_tree s a).trans (ht.trans (ShrincsForsLoaded.tree_word d)),?_⟩
  exact hl.trans (ShrincsForsLoaded.leaf_word d)

theorem next (pos : Position) (hp : pos.layer.val+1 < 5) (s : MachineState) (regs : Registers pos s) :
    Registers (pos.next hp) (ShrincsSignLayerNext.result s) := by
  refine ⟨?_,?_,?_⟩
  · change ((s.getReg .x18).setWidth 32+1#32).signExtend 64 = BitVec.ofNat 64 (pos.layer.val+1)
    rw [regs.layer]
    have increment (n : Nat) (hn : n+1 < 5) : ((BitVec.ofNat 64 n).setWidth 32+1#32).signExtend 64 = BitVec.ofNat 64 (n+1) := by
      have hn' : n ≤ 3 := by omega
      interval_cases n <;> rfl
    exact increment _ hp
  · change s.getReg .x8 >>> 9 = _
    exact (congrArg (fun w : Word => w >>> 9) regs.tree).trans (ShrincsHypertreePosition.next_tree_word pos hp)
  · change s.getReg .x8 &&& 511 = _
    exact (congrArg (fun w : Word => w &&& 511) regs.tree).trans (ShrincsHypertreePosition.next_leaf_word pos hp)

theorem next_message (s : MachineState) :
    ShrincsSignForsCompressionMessage.message (ShrincsSignLayerNext.result s) =
      s.getReg .x11 ++ s.getReg .x10 := rfl
end ShrincsGolfCandidate.ShrincsSignLayerPositionValues
#print axioms ShrincsGolfCandidate.ShrincsSignLayerPositionValues.first
#print axioms ShrincsGolfCandidate.ShrincsSignLayerPositionValues.next
