import ShrincsGolfCandidate.ShrincsHypertreeStep

/-! Full five-layer recovery from the original loaded signature. -/
namespace ShrincsGolfCandidate.ShrincsHypertreeRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthStep (currentNode)
open ShrincsForsAuthRoot (inputNode)
open ShrincsLayerRefinement (signature publicPrimitives)
open ShrincsHypertreePosition
open SLHDSA.GeneralHypertree (recoverFromPosition)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000
open ShrincsHypertreeStep

def recoverLayer (hash : Hash) (pos : Position) (message : ShrincsSha2.Node)
    (sig : SLHDSA.XmssSig ShrincsSha2.params ShrincsSha2.primitives.core) :
    ShrincsSha2.Node :=
  SLHDSA.xmssPkFromSig (publicPrimitives hash) pos.leaf.val sig message
    ShrincsMachine.publicSeed pos.toAdrs

def recoverContinuation (hash : Hash) (pos : Position) (n : Nat) (hr : pos.layer.val+n = 5)
    (message : ShrincsSha2.Node)
    (sigs : Vector (SLHDSA.XmssSig ShrincsSha2.params ShrincsSha2.primitives.core) n) :
    ShrincsSha2.Node :=
  recoverFromPosition ShrincsSha2.validated (publicPrimitives hash) ShrincsMachine.publicSeed
    pos n hr message sigs

theorem loop_root (hash : Hash) (source : MachineState) (n : Nat) (s : MachineState)
    (pos : Position) (hr : pos.layer.val+n = 5)
    (ht : s.getReg .x8 = BitVec.ofNat 64 pos.tree.val)
    (hk : s.getReg .x9 = BitVec.ofNat 64 pos.leaf.val)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = source.getMem a) :
    ShrincsBytes.unpack (currentNode (ShrincsHypertreeLoop.run hash n pos.layer.val s).state) =
      recoverFromPosition ShrincsSha2.validated (publicPrimitives hash) ShrincsMachine.publicSeed
        pos n hr (ShrincsBytes.unpack (currentNode s)) (signatures source pos n hr) := by
  induction n using Nat.twoStepInduction generalizing s pos with
  | zero =>
      have := pos.layer.isLt
      change pos.layer.val < 5 at this
      omega
  | one =>
      have hl : pos.layer.val < 5 := pos.layer.isLt
      simp only [ShrincsHypertreeLoop.run, dif_pos hl, recoverFromPosition]
      have hs := (signature_memory s source pos.layer hm).trans
        (signatures_head source pos 0 hr).symm
      have hc := congrArg (recoverLayer hash pos (ShrincsBytes.unpack (currentNode s))) hs
      dsimp only [recoverLayer] at hc
      have hresult := (iteration_root hash s pos ht hk).trans hc
      have hf : (⟨pos.layer.val, hl⟩ : Fin 5) = pos.layer := rfl
      conv_lhs => rw [hf]
      simpa only [ShrincsSha2.validated] using hresult
  | more n _ ih =>
      have hl : pos.layer.val < 5 := pos.layer.isLt
      have hnext : pos.layer.val+1 < 5 := by omega
      have hp := iteration_position hash s pos hnext ht
      have hm' : ∀ a : Word, a.toNat < 6000 →
          (ShrincsLayerIteration.trace hash s pos.layer).state.getMem a = source.getMem a := by
        intro a ha
        exact (ShrincsHypertreeInputMemory.iteration_input hash s pos.layer a ha).trans (hm a ha)
      have hrec := ih (ShrincsLayerIteration.trace hash s pos.layer).state (pos.next hnext)
        (by simp only [SLHDSA.LayerPosition.next_layer_val]; omega) hp.1 hp.2 hm'
      rw [ShrincsHypertreeLoop.run, dif_pos hl]
      change ShrincsBytes.unpack (currentNode
        (ShrincsHypertreeLoop.run hash (n+1) (pos.next hnext).layer.val
          (ShrincsLayerIteration.trace hash s pos.layer).state).state) = _
      rw [hrec, iteration_root hash s pos ht hk, signature_memory s source pos.layer hm]
      conv_rhs => rw [recoverFromPosition]
      have hh := congrArg (recoverLayer hash pos (ShrincsBytes.unpack (currentNode s)))
        (signatures_head source pos (n+1) hr)
      have he := congrArg₂
        (recoverContinuation hash (pos.next hnext) (n+1)
          (by simp only [SLHDSA.LayerPosition.next_layer_val]; omega))
        hh (signatures_tail source pos n hr)
      dsimp only [recoverContinuation, recoverLayer, ShrincsSha2.validated] at he ⊢
      exact he.symm

end ShrincsGolfCandidate.ShrincsHypertreeRefinement
#print axioms ShrincsGolfCandidate.ShrincsHypertreeRefinement.loop_root
