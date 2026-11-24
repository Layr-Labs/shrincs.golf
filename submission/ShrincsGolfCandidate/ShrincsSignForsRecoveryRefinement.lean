import ShrincsGolfCandidate.ShrincsSignForsRecoveryValues
import ShrincsGolfCandidate.ShrincsSignForsCompressionMessage
/-! The signer computes the FORS public key of its own generated signature. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsRefinement (digestParts signatureVector)
open ShrincsBoundedAddress (address)
open ShrincsForsAuthRecovery (publicPrimitives)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem message (hash : Hash) (s : MachineState) (d : BitVec 256) (tree : BitVec 36) (leaf : BitVec 9)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (indices : ∀ j, ShrincsSignForsDecodeSelection.localIndex s j = ShrincsForsIndices.indexBits d j) :
    ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message (ShrincsSignForsRecovery.completed hash s)) =
      SLHDSA.forsPkFromSig (publicPrimitives hash) (signatureVector s) (digestParts d).md.toList
        ShrincsMachine.publicSeed (address 0 tree 3 leaf 0 0) := by
  let t := (ShrincsSignForsRecovery.recovery hash s).state
  let roots := ShrincsForsSecurity.recoveredRoots (publicPrimitives hash) ShrincsMachine.publicSeed
    (address 0 tree 3 leaf 0 0) (digestParts d).md.toList (signatureVector s)
  have hv := ShrincsSignForsRecoveryValues.recovery_values hash s d tree leaf ht hl indices
  have hn : (List.ofFn fun i : Fin 10 => ShrincsBytes.unpack (ShrincsForsCompression.node t i)) = roots.toList := by
    have he : Vector.ofFn (fun i : Fin 10 => roots[i.val]) = roots := Vector.ofFn_getElem
    have hlist := congrArg Vector.toList he
    rw [Vector.toList_ofFn] at hlist
    apply Eq.trans _ hlist
    apply congrArg List.ofFn
    funext i
    exact (hv.roots i i.isLt).trans (ShrincsForsRefinement.expected_root hash s d tree leaf i)
  have h := ShrincsSignForsCompressionMessage.completed_value hash s tree leaf hv.treeReg hv.leafReg
  change ShrincsBytes.unpack _ = (ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed
    (address 0 tree 4 leaf 0 0) (List.ofFn fun i : Fin 10 => ShrincsBytes.unpack (ShrincsForsCompression.node t i)) at h
  rw [hn] at h
  rw [SLHDSA.forsPkFromSig_eq_tl,ShrincsForsRefinement.compression_address]
  exact h

end ShrincsGolfCandidate.ShrincsSignForsRecoveryRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryRefinement.message
