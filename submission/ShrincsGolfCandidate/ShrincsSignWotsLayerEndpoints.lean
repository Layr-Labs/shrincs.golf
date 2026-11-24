import ShrincsGolfCandidate.ShrincsSignWotsRecoveredEndpoints
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryDigitValues
import ShrincsGolfCandidate.ShrincsSignLayerRecovery
import ShrincsGolfCandidate.ShrincsForsAuthInputMemory
import ShrincsGolfCandidate.ShrincsSignatureMemory
/-! The recovered endpoint array corresponds to the WOTS signature, message, and address of the signed layer. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsLayerEndpoints
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignLayerRecovery (prepared branched wots)
open ShrincsSignLayerNext (current)
open ShrincsSignLayerInvariant (Signed)
open ShrincsWotsRecoveredEndpoints (node digitValue)
open ShrincsSignWotsRecoveredEndpoints (signature)
open ShrincsSignatureMemory (xmss)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem signature_eq (k : Fin 4) (s : MachineState) (hs : Signed (current k) s) :
    signature (prepared k s) = (xmss s (current k)).wots := by
  unfold signature xmss
  apply congrArg Vector.ofFn
  funext i
  apply congrArg ShrincsBytes.unpack
  have hp : (prepared k s).getReg .x21 = BitVec.ofNat 64 (2480+704*k.val) := by
    have hp' : (prepared k s).getReg .x21 = (branched k s).getReg .x21 := rfl
    exact hp'.trans ((ShrincsSignLayerRecovery.branched_pointer k s).trans hs.pointer)
  unfold ShrincsSignWotsRecoveryElementValues.signatureNode ShrincsForsAuthRoot.inputNode
  rw [hp]
  simp only [← BitVec.ofNat_add,Nat.add_assoc,current,Fin.val_mk]
  have preserved (a : Word) (ha : a.toNat < 6000) : (prepared k s).getMem a = s.getMem a := by
    have hb : (branched k s).getMem a = s.getMem a := by fin_cases k <;> rfl
    exact (ShrincsForsAuthInputMemory.preserves_input ShrincsSignWotsRecoveryDecode.prepare.res (by shrincs_eval) _ a ha).trans hb
  apply congrArg₂ BitVec.append <;> apply preserved <;>
    simp only [BitVec.toNat_ofNat] <;> have := i.isLt <;> have := k.isLt <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem reference (hash : Hash) (k : Fin 4) (s : MachineState) (hs : Signed (current k) s)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64) (hk : s.getReg .x9 = leaf.setWidth 64)
    (i : Fin 35) : ShrincsBytes.unpack (node (wots hash k s).state i) = (SLHDSA.wotsPkFromSigTops (ShrincsWotsSecurity.rawPrimitives hash)
      (xmss s (current k)).wots (ShrincsBytes.unpack (ShrincsSignWotsDigitValues.message s)) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf 0 0)).get i := by
  have hly : (prepared k s).getReg .x18 = layer.setWidth 64 := by
    exact (ShrincsSignLayerRecovery.prepared_context k s hs).layerIndex.trans (hs.layerIndex.symm.trans hl)
  have htr : (prepared k s).getReg .x8 = tree.setWidth 64 := by fin_cases k <;> exact ht
  have hlf : (prepared k s).getReg .x9 = leaf.setWidth 64 := by fin_cases k <;> exact hk
  have hmsg : ShrincsSignWotsDigitValues.message (branched k s) = ShrincsSignWotsDigitValues.message s := by fin_cases k <;> rfl
  have hd (j : Fin 35) : digitValue (prepared k s) j = SLHDSA.chainStepsCore ShrincsSha2.primitives.core
      (ShrincsBytes.unpack (ShrincsSignWotsDigitValues.message s)) j.val := by
    have h := ShrincsSignWotsRecoveryDigitValues.steps (branched k s) j
    rw [hmsg] at h
    exact h
  have h := ShrincsSignWotsRecoveredEndpoints.reference_endpoints hash (prepared k s) (ShrincsSignLayerRecovery.prepared_invariant k s hs)
    _ _ _ hly htr hlf _ hd i
  rw [signature_eq k s hs] at h
  exact h
end ShrincsGolfCandidate.ShrincsSignWotsLayerEndpoints
#print axioms ShrincsGolfCandidate.ShrincsSignWotsLayerEndpoints.reference
