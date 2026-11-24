import ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainValues
import ShrincsGolfCandidate.ShrincsSignWotsLoopPreserved
import ShrincsGolfCandidate.ShrincsWotsRecoveredEndpoints
/-! Each endpoint store writes the reference chain starting at the loaded signature element and digit. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryElementValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsPublicContext (current)
open ShrincsSignWotsPublicValue (outputBits)
open ShrincsSignWotsChainNodes (AddressRegs)
open ShrincsSignWotsRecoveryLoaded (loaded digit)
open ShrincsSignWotsRecoveryChainBody (branch exitChain)
open ShrincsWotsRecoveredEndpoints (node digitValue)
open ShrincsBoundedAddress (address)
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def signatureNode (s : MachineState) (i : Fin 35) : Bytes 16 :=
  s.getMem (s.getReg .x21 + BitVec.ofNat 64 (16*i.val+8)) ++ s.getMem (s.getReg .x21 + BitVec.ofNat 64 (16*i.val))

def expected (hash : Hash) (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (i : Fin 35) : ShrincsSha2.Node := SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash)
  ShrincsMachine.publicSeed (address layer tree 0 leaf (BitVec.ofNat 6 i.val) 0)
  (ShrincsBytes.unpack (signatureNode s i)) (digitValue s i) (15-digitValue s i)

theorem load_output (s : MachineState) (i : Fin 35) : outputBits (loaded s i) = signatureNode s i := by
  fin_cases i <;> first | rfl | (change s.getMem (s.getReg .x21+8) ++ s.getMem (s.getReg .x21) = s.getMem (s.getReg .x21+8) ++ s.getMem (s.getReg .x21+0#64); rw [BitVec.add_zero])

theorem load_current (s : MachineState) (i : Fin 35) : current (loaded s i) = signatureNode s i := by
  have h (half : Fin 2) : readMem {} ⟨none,BitVec.ofNat 64 (16777096+8*half.val)⟩ (ShrincsSignWotsRecoveryLoad.result i).st.mem =
      some (.ld (⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+8*half.val)⟩ : Addr).toE,[]) := by
    fin_cases i <;> fin_cases half <;> shrincs_kernel_rfl
  have hh := Result.toState_getMem_of_read _ s (h 1) (by simp [Oblig.all])
  have hl := Result.toState_getMem_of_read _ s (h 0) (by simp [Oblig.all])
  simp only [Fin.val_one,Nat.mul_one,Fin.val_zero,Nat.mul_zero,Nat.add_zero] at hh hl
  have he (off : Nat) : (.ld (⟨some (.reg .x21),BitVec.ofNat 64 off⟩ : Addr).toE : E).eval s =
      s.getMem (s.getReg .x21+BitVec.ofNat 64 off) := by
    rw [E.eval,Addr.toE_eval]; rfl
  exact congrArg₂ BitVec.append (hh.trans (he _)) (hl.trans (he _))

theorem body (hash : Hash) (s : MachineState) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (d : Fin 16) (h : AddressRegs layer tree leaf chain s) (hout : outputBits s = current s) :
    ShrincsBytes.unpack (outputBits (ShrincsSignWotsRecoveryChainBody.result hash s d)) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed (address layer tree 0 leaf chain 0)
        (ShrincsBytes.unpack (current s)) d.val (15-d.val) := by
  let t := (branch d).toState s
  have hb : outputBits t = outputBits s := by fin_cases d <;> rfl
  have hv : current t = current s := by fin_cases d <;> rfl
  have hr : AddressRegs layer tree leaf chain t :=
    ⟨(ShrincsSignWotsRecoveryPreserved.branch s d 2).trans h.layerReg,
    (ShrincsSignWotsRecoveryPreserved.branch s d 0).trans h.treeReg,
    (ShrincsSignWotsRecoveryPreserved.branch s d 1).trans h.leafReg,
    (ShrincsSignWotsRecoveryPreserved.branch s d 3).trans h.chainReg⟩
  have hc : t.getReg .x25 = BitVec.ofNat 64 d.val := by fin_cases d <;> rfl
  unfold ShrincsSignWotsRecoveryChainBody.result
  split
  · rename_i hd
    rw [hd,Nat.sub_self,SLHDSA.chain_zero]
    exact congrArg ShrincsBytes.unpack (hb.trans hout)
  · have he (u : MachineState) : outputBits (exitChain.res.toState u) = outputBits u := rfl
    rw [he, ShrincsSignWotsRecoveryChainBody.completed,
      ShrincsSignWotsRecoveryChainValues.run_output hash (15-d.val) t (hb.trans (hout.trans hv.symm))]
    exact (ShrincsSignWotsRecoveryChainValues.loop hash _ _ _ _ (15-d.val) d.val (by have := d.isLt; omega) t hr hc).trans
      (congrArg (fun b => SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (address layer tree 0 leaf chain 0) (ShrincsBytes.unpack b) d.val (15-d.val)) hv)

theorem iteration (hash : Hash) (s : MachineState) (i : Fin 35) (hd : digitValue s i ≤ 15)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (hl : s.getReg .x18 = layer.setWidth 64)
    (ht : s.getReg .x8 = tree.setWidth 64) (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack (node (ShrincsSignWotsRecoveryIteration.result hash s i hd) i) = expected hash s layer tree leaf i := by
  let t := ShrincsSignWotsRecoveryIteration.chain hash s i hd
  have hs : node (ShrincsSignWotsRecoveryIteration.result hash s i hd) i = outputBits t :=
    congrArg₂ BitVec.append (ShrincsSignWotsRecoveryStore.stored_high t i) (ShrincsSignWotsRecoveryStore.stored_low t i)
  have hc : BitVec.ofNat 64 i.val = (BitVec.ofNat 6 i.val).setWidth 64 := by fin_cases i <;> rfl
  have hr : AddressRegs layer tree leaf (BitVec.ofNat 6 i.val) (loaded s i) :=
    ⟨(ShrincsSignWotsLoopPreserved.recovery_load s i 2).trans hl,(ShrincsSignWotsLoopPreserved.recovery_load s i 0).trans ht,
    (ShrincsSignWotsLoopPreserved.recovery_load s i 1).trans hk, (ShrincsSignWotsRecoveryLoad.parameters s i).2.1.trans hc⟩
  rw [hs]
  have h := body hash (loaded s i) _ _ _ _ (digit s i hd) hr ((load_output s i).trans (load_current s i).symm)
  rw [load_current] at h
  exact h
end ShrincsGolfCandidate.ShrincsSignWotsRecoveryElementValues
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryElementValues.iteration
