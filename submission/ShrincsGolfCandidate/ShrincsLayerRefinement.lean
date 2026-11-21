import ShrincsGolfCandidate.ShrincsWotsRecoveryRefinement
import ShrincsGolfCandidate.ShrincsXmssAuthRefinement
import ShrincsGolfCandidate.ShrincsSignatureMemory

/-! One compiled hypertree layer recovers the reference XMSS root from
the signature nodes in the original input memory. -/
namespace ShrincsGolfCandidate.ShrincsLayerRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthStep (currentNode)
open ShrincsForsAuthRoot (inputNode)
open ShrincsBoundedAddress (address)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

abbrev signature := ShrincsSignatureMemory.xmss

theorem prepared_signature (s : MachineState) (layer : Fin 5) :
    ShrincsWotsRecoveredEndpoints.signature (ShrincsLayerChains.prepared s layer) =
      (signature s layer).wots := by
  apply congrArg Vector.ofFn
  funext i
  apply congrArg ShrincsBytes.unpack
  unfold ShrincsWotsLoadRefinement.signatureNode inputNode
  rw [ShrincsLayerChains.prepared, (ShrincsLayerPrepare.parameters s layer).2.2.1]
  simp only [← BitVec.ofNat_add, Nat.add_assoc]
  apply congrArg₂ BitVec.append
  all_goals
    apply ShrincsWotsInputMemory.prepared_input
    simp only [BitVec.toNat_ofNat]
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    have := layer.isLt
    have := i.isLt
    omega

theorem compressed_sibling (hash : Hash) (s : MachineState) (layer : Fin 5) (i : Fin 9) :
    inputNode (ShrincsLayerExecution.compressed hash s layer) (2480+704*layer.val+560) i.val =
      inputNode s (3040+704*layer.val) i.val := by
  have hb : 2480+704*layer.val+560 = 3040+704*layer.val := by omega
  unfold inputNode
  rw [hb]
  apply congrArg₂ BitVec.append
  all_goals
    apply ShrincsWotsInputMemory.layer_compressed_input
    simp only [BitVec.toNat_ofNat]
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    have := layer.isLt
    have := i.isLt
    omega

theorem loop_position (hash : Hash) (n i : Nat) (s : MachineState)
    (hs : ShrincsWotsOuterInvariant.Invariant i s) (r : Reg)
    (hr : r = .x8 ∨ r = .x9) :
    (ShrincsWotsOuterLoop.run hash n i s hs).state.getReg r = s.getReg r := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
      by_cases hi : i < 35
      · simp only [ShrincsWotsOuterLoop.run, dif_pos hi]
        exact (ih (i+1) _ _).trans
          (ShrincsWotsRecoveredEndpoints.next_position hash s ⟨i, hi⟩ _ r hr)
      · simp only [ShrincsWotsOuterLoop.run, dif_neg hi]

theorem compressed_position (hash : Hash) (s : MachineState) (layer : Fin 5)
    (r : Reg) (hr : r = .x8 ∨ r = .x9) :
    (ShrincsLayerExecution.compressed hash s layer).getReg r = s.getReg r := by
  have hc (t : MachineState) (answer : BitVec 256) :
      (ShrincsWotsCompressExecution.returned t answer).getReg r = t.getReg r := by
    rcases hr with rfl | rfl <;> rfl
  rw [ShrincsLayerExecution.compressed, hc, ShrincsLayerChains.trace, loop_position hash _ _ _ _ r hr]
  rcases hr with rfl | rfl <;> fin_cases layer <;> rfl

theorem compressed_layer (hash : Hash) (s : MachineState) (layer : Fin 5) :
    (ShrincsLayerExecution.compressed hash s layer).getReg .x18 =
      (BitVec.ofNat 3 layer.val).setWidth 64 := by
  rw [ShrincsLayerExecution.compressed,
    ShrincsLayerRegisters.compress_registers _ _ (ShrincsLayerChains.exit_invariant hash s layer).endpoints
      .x18 (by decide),
    ShrincsLayerChains.trace, ShrincsLayerRegisters.loop_layer,
    ShrincsLayerChains.prepared, (ShrincsLayerPrepare.parameters s layer).2.1]
  fin_cases layer <;> rfl

/-- All five layer positions use the exact loaded XMSS signature and incoming node. -/
theorem returned_root (hash : Hash) (s : MachineState) (layer : Fin 5)
    (tree : BitVec 36) (leaf : BitVec 9)
    (ht : s.getReg .x8 = tree.setWidth 64) (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack (currentNode (ShrincsLayerExecution.returned hash s layer)) =
      SLHDSA.xmssPkFromSig (ShrincsWotsSecurity.rawPrimitives hash) leaf.toNat
        ⟨(signature s layer).wots, (signature s layer).auth⟩
        (ShrincsBytes.unpack (ShrincsWotsChecksumRefinement.message s))
        ShrincsMachine.publicSeed (address (BitVec.ofNat 3 layer.val) tree 0 0 0 0) := by
  rw [ShrincsLayerExecution.returned,
    ShrincsXmssAuthRefinement.returned_root hash _ (2480+704*layer.val) _ tree leaf
      (by have := layer.isLt; omega)
      (ShrincsLayerExecution.compressed_pointer hash s layer) (compressed_layer hash s layer)
      ((compressed_position hash s layer .x8 (Or.inl rfl)).trans ht)
      ((compressed_position hash s layer .x9 (Or.inr rfl)).trans hk),
    SLHDSA.xmssPkFromSig_eq_climb]
  have hw := ShrincsWotsRecoveryRefinement.layer_node hash s layer tree leaf ht hk
  rw [prepared_signature] at hw
  change ShrincsBytes.unpack (currentNode (ShrincsLayerExecution.compressed hash s layer)) = _ at hw
  rw [hw]
  have ha : SLHDSA.wotsLeafAdrs (address (BitVec.ofNat 3 layer.val) tree 0 0 0 0) leaf.toNat =
      address (BitVec.ofNat 3 layer.val) tree 0 leaf 0 0 := by
    simp [SLHDSA.wotsLeafAdrs, SLHDSA.Adrs.setTypeAndClear,
      SLHDSA.Adrs.setKeyPairAddress, SLHDSA.AddrType.toCode, address]
  rw [ha]
  have hs : (List.ofFn fun i : Fin 9 => ShrincsBytes.unpack
      (inputNode (ShrincsLayerExecution.compressed hash s layer) (2480+704*layer.val+560) i.val)) =
      (signature s layer).auth.toList := by
    simp only [compressed_sibling, signature, ShrincsSignatureMemory.xmss, Vector.toList_ofFn]
  rw [hs]

abbrev publicPrimitives (hash : Hash) :=
  ShrincsFullOracle.FixedAnswer.publicPrimitives ShrincsSha2.primitives.core
    (ShrincsRawOracle.answers hash)

/-- The same recovery in the public interpreter, with the original wire-signature type. -/
theorem public_root (hash : Hash) (s : MachineState) (layer : Fin 5)
    (tree : BitVec 36) (leaf : BitVec 9)
    (ht : s.getReg .x8 = tree.setWidth 64) (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack (currentNode (ShrincsLayerExecution.returned hash s layer)) =
      SLHDSA.xmssPkFromSig (publicPrimitives hash) leaf.toNat
        (signature s layer) (ShrincsBytes.unpack (ShrincsWotsChecksumRefinement.message s))
        ShrincsMachine.publicSeed (address (BitVec.ofNat 3 layer.val) tree 0 0 0 0) := by
  have hr := returned_root hash s layer tree leaf ht hk
  have hc := ShrincsFullOracle.FixedAnswer.recover_originalXmss
    ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash) leaf.toNat
    ⟨(signature s layer).wots, (signature s layer).auth⟩
    (ShrincsBytes.unpack (ShrincsWotsChecksumRefinement.message s)) ShrincsMachine.publicSeed
    (address (BitVec.ofNat 3 layer.val) tree 0 0 0 0)
  exact hr.trans hc.symm

end ShrincsGolfCandidate.ShrincsLayerRefinement
#print axioms ShrincsGolfCandidate.ShrincsLayerRefinement.returned_root
#print axioms ShrincsGolfCandidate.ShrincsLayerRefinement.public_root
