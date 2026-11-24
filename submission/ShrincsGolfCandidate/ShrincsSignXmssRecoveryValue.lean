import ShrincsGolfCandidate.ShrincsSignXmssRecoveryClimb
import ShrincsGolfCandidate.ShrincsSignForsRecoveryArguments
import ShrincsGolfCandidate.ShrincsSignatureMemory
/-! A recovered signing XMSS root uses the compressed WOTS leaf and the layer’s nine signature nodes. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssRecoveryValue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignXmssRecovery (called answer trace result)
open ShrincsForsAuthRoot (inputNode)
open ShrincsForsAuthStep (currentNode)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem called_fields (s : MachineState) (a : BitVec 256) :
    let t := ShrincsSignWotsRootCompression.returned s a
    t.getReg .x7 = 0 ∧ t.getReg .x14 = s.getReg .x9 ∧ t.getReg .x15 = s.getReg .x18 ∧
    t.getReg .x16 = s.getReg .x8 ∧ t.getReg .x17 = 2 := by
  let f := ShrincsSignWotsRootCompression.frame.res.toState s
  have hr (u : MachineState) : (ShrincsSignWotsRootCompression.returnFrame.res.toState u).getReg .x16 = u.getMem 16776120#64 := rfl
  have h (u : MachineState) (hp : u.getReg .x12 = 16775448) : (writeHash u a).getMem 16776120#64 = u.getMem 16776120#64 := by
    simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hp]
    simp (disch := decide) only [MachineState.getMem_setMem_ne]
  have hx : f.getMem 16776120#64 = s.getReg .x8 := by
    apply Result.toState_getMem_of_read ShrincsSignWotsRootCompression.frame.res s
      (cfg := {}) (k := ⟨none,16776120#64⟩) (e := .reg .x8) (os := []) (by shrincs_kernel_rfl) (by simp [Oblig.all])
  exact ⟨rfl,rfl,rfl,(hr (writeHash f a)).trans ((h f rfl).trans hx),rfl⟩

theorem called_node (hash : Hash) (s : MachineState) : currentNode (called hash s) = (answer hash s).extractLsb' 0 128 := by
  let a := answer hash s
  let f := ShrincsSignWotsRootCompression.frame.res.toState s
  have hr : currentNode (called hash s) =
      currentNode (ShrincsSignForsRecoveryLeaf.returnFrame.res.toState (writeHash f a)) := by
    unfold currentNode
    change ((ShrincsSignWotsRootCompression.returnFrame.res.st.regs.get .x11).eval (writeHash f a) ++
      (ShrincsSignWotsRootCompression.returnFrame.res.st.regs.get .x10).eval (writeHash f a)) =
      ((ShrincsSignForsRecoveryLeaf.returnFrame.res.st.regs.get .x11).eval (writeHash f a) ++
      (ShrincsSignForsRecoveryLeaf.returnFrame.res.st.regs.get .x10).eval (writeHash f a))
    have h0 : ShrincsSignWotsRootCompression.returnFrame.res.st.regs.get .x10 =
      ShrincsSignForsRecoveryLeaf.returnFrame.res.st.regs.get .x10 := by shrincs_kernel_rfl
    have h1 : ShrincsSignWotsRootCompression.returnFrame.res.st.regs.get .x11 =
      ShrincsSignForsRecoveryLeaf.returnFrame.res.st.regs.get .x11 := by shrincs_kernel_rfl
    rw [h0,h1]
  rw [hr,currentNode,ShrincsSignForsRecoveryArguments.high,ShrincsSignForsRecoveryArguments.low]
  have h12 : f.getReg .x12 = 16775448 := rfl
  simp (disch := decide) only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, h12,
    MachineState.getMem_setMem_ne]
  exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)

theorem low_memory (hash : Hash) (s : MachineState) (p : Word) (hp : p.toNat < 6000) :
    (called hash s).getMem p = s.getMem p := by
  have h1 := ShrincsForsAuthInputMemory.preserves_input ShrincsSignWotsRootCompression.returnFrame.res (by shrincs_eval)
  have h2 := ShrincsForsAuthInputMemory.preserves_input ShrincsSignWotsRootCompression.frame.res (by shrincs_eval)
  exact (h1 _ p hp).trans ((ShrincsSignForsStoreMemory.hash_saved _ _ p hp rfl).trans (h2 s p hp))

theorem returned_root (hash : Hash) (s : MachineState) (j : Fin 5) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hb : s.getReg .x21 = BitVec.ofNat 64 (2480+704*j.val))
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64) (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack (currentNode (result hash s)) = PerfectMerkleTree.climb
      (SLHDSA.xmssNodeHash (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 0 0 0)) leaf.toNat
      (ShrincsBytes.unpack ((answer hash s).extractLsb' 0 128)) (ShrincsSignatureMemory.xmss s j).auth.toList := by
  let base := 3040+704*j.val
  let t := called hash s
  let u := ShrincsSignXmssAuthSetup.setup.res.toState t
  have hs := ShrincsSignXmssAuthSetup.saved_arguments t
  have hf := called_fields s (answer hash s)
  have hp : ShrincsSignAuthBoundedContext.Parameters u layer tree 2 0 :=
    ⟨hs.2.1.trans (hf.2.2.1.trans hl), hs.2.2.1.trans (hf.2.2.2.1.trans ht),
     hs.2.2.2.1.trans hf.2.2.2.2, hs.2.2.2.2.trans hf.1⟩
  have hm (p : Word) (hp : p.toNat < 6000) : u.getMem p = s.getMem p :=
    (ShrincsForsAuthInputMemory.preserves_input ShrincsSignXmssAuthSetup.setup.res (by shrincs_eval) t p hp).trans (low_memory hash s p hp)
  have hi : u.getReg .x14 = (leaf.setWidth 17).setWidth 64 := by
    have h := (ShrincsSignXmssAuthSetup.loop_registers t).2.2.2.2.2.2.2.trans (hf.2.1.trans hk)
    rw [BitVec.setWidth_setWidth (by decide : ¬(17 < 9 ∧ 17 < 64))]
    exact h
  have hr := ShrincsSignXmssRecoveryClimb.walk_root hash 9 u s base 0 layer tree (leaf.setWidth 17) (by decide)
    (ShrincsSignXmssAuthInvariant.setup_invariant base t (ShrincsSignXmssRecovery.called_pointer hash s j hb))
    (by have := j.isLt; dsimp [base]; omega) hp hi hm
  have hx := ShrincsSignAuthExit.preserved_node (trace hash s).state
  have hn : currentNode (result hash s) = _ := (congrArg₂ BitVec.append hx.2 hx.1).trans hr
  rw [hn, ShrincsXmssAuthRefinement.climb_eq, ShrincsAuthClimbReference.xmss_recovery hash layer tree _ 9 (by decide),
    ShrincsAuthClimbReference.path_eq_ofFn, BitVec.toNat_setWidth_of_le (by decide : 9 ≤ 17)]
  have he : currentNode u = currentNode t := rfl
  rw [he,called_node]
  rfl

end ShrincsGolfCandidate.ShrincsSignXmssRecoveryValue
#print axioms ShrincsGolfCandidate.ShrincsSignXmssRecoveryValue.returned_root
