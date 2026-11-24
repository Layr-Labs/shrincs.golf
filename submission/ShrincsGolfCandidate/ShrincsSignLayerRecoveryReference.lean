import ShrincsGolfCandidate.ShrincsSignWotsLayerEndpoints
import ShrincsGolfCandidate.ShrincsSignXmssRecoveryReference
import ShrincsGolfCandidate.ShrincsSignSignaturePrefix
import ShrincsGolfCandidate.ShrincsSignLayerRegisterFrames
import ShrincsGolfCandidate.ShrincsSignLayerRecoveryInput

/-! Each complete signing-layer recovery writes the XMSS public key of the just-produced signature. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerRecoveryReference
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLayerRecovery (prepared wots result)
open ShrincsSignLayerNext (current)
open ShrincsSignatureMemory (xmss)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem message (hash : Hash) (k : Fin 4) (s : MachineState) (hs : ShrincsSignLayerInvariant.Signed (current k) s)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64) (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message (result hash k s)) =
      SLHDSA.xmssPkFromSig (ShrincsFullOracle.FixedAnswer.publicPrimitives ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash))
        leaf.toNat (xmss s (current k))
        (ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message s)) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 0 0 0) := by
  let t := (wots hash k s).state
  let m := ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message s)
  have keep := ShrincsSignLayerRegisterFrames.recovery_wots hash k s hs
  have sig : xmss t (current k) = xmss s (current k) :=
    ShrincsSignSignaturePrefix.xmss_mem s t (current k) (fun addr ha => by
      have hb : addr.toNat < 6000 := by have := (current k).isLt; omega
      exact (ShrincsSignLayerRecoveryInput.loop hash 35 0 (prepared k s) addr hb).trans (ShrincsSignLayerRecoveryInput.prepared k s addr hb))
  have hend : ShrincsSignWotsCompressionReference.Endpoints hash t (current k) layer tree leaf m := by
    intro i
    rw [sig]
    exact ShrincsSignWotsLayerEndpoints.reference hash k s hs layer tree leaf hl ht hk i
  have h := ShrincsSignXmssRecoveryReference.next_message hash t (current k) layer tree leaf m
    (ShrincsSignLayerRecovery.wots_pointer hash k s hs) ((keep 0).trans hl) ((keep 1).trans ht) ((keep 2).trans hk) hend
  rw [sig] at h
  exact h
end ShrincsGolfCandidate.ShrincsSignLayerRecoveryReference
#print axioms ShrincsGolfCandidate.ShrincsSignLayerRecoveryReference.message
