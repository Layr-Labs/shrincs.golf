import ShrincsGolfCandidate.ShrincsSignWotsChainNodes
import ShrincsGolfCandidate.ShrincsSignWotsPrfValue
/-! One compiled WOTS signature element is its secret extended by the selected digit. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsElementValue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsPublicContext (current)
open ShrincsSignWotsPublicValue (outputBits)
open ShrincsSignWotsChainNodes (AddressRegs)
open ShrincsSignWotsSigningChain (selected secret digit)
open ShrincsBoundedAddress (address)
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private theorem select_node (s : MachineState) (i : Fin 35) :
    let t := (ShrincsSignWotsSelect.frame i).toState s
    current t = outputBits s ∧ outputBits t = outputBits s := by
  have h0 : readMem {} ⟨none,16777096⟩ (ShrincsSignWotsSelect.frame i).st.mem = some (.reg .x10,[]) := by fin_cases i <;> rfl
  have h1 : readMem {} ⟨none,16777104⟩ (ShrincsSignWotsSelect.frame i).st.mem = some (.reg .x11,[]) := by fin_cases i <;> rfl
  exact ⟨congrArg₂ BitVec.append (Result.toState_getMem_of_read _ s h1 (by simp [Oblig.all]))
    (Result.toState_getMem_of_read _ s h0 (by simp [Oblig.all])), by fin_cases i <;> rfl⟩

private theorem select_regs (hash : Hash) (s : MachineState) (i : Fin 35) (layer : BitVec 3)
    (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6) (hr : AddressRegs layer tree leaf chain s)
    (hi : s.getReg .x19 = BitVec.ofNat 64 i.val) (hb : s.getReg .x23 = 16776424) :
    AddressRegs layer tree leaf chain (selected hash s i) := by
  have reg (r : Fin 10) : (secret hash s).getReg (ShrincsSignWotsPreserved.reg r) = s.getReg (ShrincsSignWotsPreserved.reg r) :=
    ShrincsSignWotsPreserved.secret_register s _ r
  have keep (r : Fin 10) := ShrincsSignWotsPreserved.select_register (secret hash s) i r
    ((reg 3).trans hi) ((reg 6).trans hb)
  exact ⟨(keep 2).trans ((reg 2).trans hr.layerReg),(keep 0).trans ((reg 0).trans hr.treeReg),
    (keep 1).trans ((reg 1).trans hr.leafReg),(keep 3).trans ((reg 3).trans hr.chainReg)⟩

theorem body (hash : Hash) (s : MachineState) (d : Fin 16) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (hr : AddressRegs layer tree leaf chain s)
    (hnode : outputBits s = current s) :
    ShrincsBytes.unpack (outputBits (ShrincsSignWotsChainBody.result hash s d)) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (address layer tree 0 leaf chain 0) (ShrincsBytes.unpack (current s)) 0 d.val := by
  unfold ShrincsSignWotsChainBody.result
  split
  · rename_i hz
    rw [hz,SLHDSA.chain_zero,hnode]
  · let t := ShrincsSignWotsChainBody.initCounter.res.toState s
    have ht : AddressRegs layer tree leaf chain t := ⟨hr.layerReg,hr.treeReg,hr.leafReg,hr.chainReg⟩
    have hv := ShrincsSignWotsChainNodes.loop hash layer tree leaf chain (ShrincsBytes.unpack (current s)) d.val 0
      (by have := d.isLt; omega) t ht rfl rfl
    have h := ShrincsSignWotsChainNodes.output_after_loop hash d.val t hnode
    have exit (u : MachineState) : outputBits (ShrincsSignWotsChainBody.exitChain.res.toState u) = outputBits u := rfl
    exact (congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) ((exit _).trans h)).trans (by simpa only [Nat.zero_add] using hv)

theorem element (hash : Hash) (s : MachineState) (i : Fin 35) (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hr : AddressRegs layer tree leaf chain s) (hk : s.getReg .x22 = 5)
    (hi : s.getReg .x19 = BitVec.ofNat 64 i.val) (hb : s.getReg .x23 = 16776424) :
    ShrincsBytes.unpack (outputBits (ShrincsSignWotsSigningChain.result hash s i hd)) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed (address layer tree 0 leaf chain 0)
        ((ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed (ShrincsSignChainResult.seed s)
          (address layer tree 5 leaf chain 0)) 0 (digit s i hd).val := by
  have sel := select_node (secret hash s) i
  have hs := select_regs hash s i layer tree leaf chain hr hi hb
  have vh := ShrincsSignWotsPrfValue.value hash s layer tree leaf chain hr.layerReg hk hr.treeReg hr.leafReg hr.chainReg
  have start := (congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) sel.1).trans vh
  have value := body hash (selected hash s i) (digit s i hd) layer tree leaf chain hs (sel.2.trans sel.1.symm)
  exact value.trans (congrArg (fun v => SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
    (address layer tree 0 leaf chain 0) v 0 (digit s i hd).val) start)
end ShrincsGolfCandidate.ShrincsSignWotsElementValue
#print axioms ShrincsGolfCandidate.ShrincsSignWotsElementValue.element
