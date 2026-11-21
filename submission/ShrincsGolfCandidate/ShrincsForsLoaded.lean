import ShrincsGolfCandidate.ShrincsForsRefinement
import ShrincsGolfCandidate.ShrincsHypertreeLoaded

/-! FORS recovery and the surviving hypertree position for the actual verifier input. -/
namespace ShrincsGolfCandidate.ShrincsForsLoaded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsRefinement (signatureVector digestParts)
open ShrincsForsAuthRecovery (publicPrimitives)
open ShrincsForsAuthStep (currentNode)
open ShrincsForsLoopSetup (loopStart digestAnswer)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def treeBits (a : BitVec 256) : BitVec 36 := BitVec.ofNat 36 (digestParts a).idxTree.val
def leafBits (a : BitVec 256) : BitVec 9 := BitVec.ofNat 9 (digestParts a).idxLeaf.val

theorem tree_word (a : BitVec 256) : (treeBits a).setWidth 64 =
    BitVec.ofNat 64 (digestParts a).idxTree.val := by
  have h : (digestParts a).idxTree.val < 2^36 := (digestParts a).idxTree.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [treeBits, BitVec.toNat_setWidth_of_le (by decide : 36 ≤ 64), BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : (digestParts a).idxTree.val < 2^64)]

theorem leaf_word (a : BitVec 256) : (leafBits a).setWidth 64 =
    BitVec.ofNat 64 (digestParts a).idxLeaf.val := by
  have h : (digestParts a).idxLeaf.val < 2^9 := (digestParts a).idxLeaf.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [leafBits, BitVec.toNat_setWidth_of_le (by decide : 9 ≤ 64), BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : (digestParts a).idxLeaf.val < 2^64)]

theorem setup_tree (s : MachineState) :
    (ShrincsForsLoopSetup.setup.res.toState s).getReg .x8 = s.getReg .x8 := rfl

theorem setup_leaf (s : MachineState) :
    (ShrincsForsLoopSetup.setup.res.toState s).getReg .x9 = s.getReg .x9 := rfl

theorem start_tree (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    (loopStart hash message pk bits).getReg .x8 =
      (treeBits (digestAnswer hash message pk bits)).setWidth 64 := by
  rw [loopStart, setup_tree, tree_word]
  apply BitVec.eq_of_toNat_eq
  have h : (digestParts (digestAnswer hash message pk bits)).idxTree.val < 2^64 := by
    have hb := (digestParts (digestAnswer hash message pk bits)).idxTree.isLt
    change _ < 2^36 at hb
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  exact (ShrincsDigestPosition.positions_after _ _).1

theorem start_leaf (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    (loopStart hash message pk bits).getReg .x9 =
      (leafBits (digestAnswer hash message pk bits)).setWidth 64 := by
  rw [loopStart, setup_leaf, leaf_word]
  apply BitVec.eq_of_toNat_eq
  have h : (digestParts (digestAnswer hash message pk bits)).idxLeaf.val < 2^64 := by
    have hb := (digestParts (digestAnswer hash message pk bits)).idxLeaf.isLt
    change _ < 2^9 at hb
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  exact (ShrincsDigestPosition.positions_after _ _).2

theorem loaded_signatures (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    signatureVector (ShrincsLoadedInputs.loaded message pk bits) =
      (ShrincsSignatureSlices.decode bits).fors := by
  apply Vector.ext
  intro i hi
  simp only [signatureVector, Vector.getElem_ofFn]
  exact ShrincsSignatureMemory.fors_loaded message pk bits ⟨i, hi⟩

theorem loaded_values (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    ShrincsForsRecoveredRoots.Values hash (ShrincsLoadedInputs.loaded message pk bits)
      (digestAnswer hash message pk bits) (treeBits (digestAnswer hash message pk bits))
      (leafBits (digestAnswer hash message pk bits)) 0 (loopStart hash message pk bits) :=
  ⟨ShrincsForsLoopSetup.setup_invariant _, start_tree hash message pk bits,
    start_leaf hash message pk bits, ShrincsForsDecodedIndices.setup_globalIndex _ _,
    ShrincsForsInputMemory.loop_start_input hash message pk bits,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem loaded_root (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    ShrincsBytes.unpack (currentNode (ShrincsForsExecution.result hash (loopStart hash message pk bits))) =
      SLHDSA.forsPkFromSig (publicPrimitives hash) (ShrincsSignatureSlices.decode bits).fors
        (digestParts (digestAnswer hash message pk bits)).md.toList ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address 0 (treeBits (digestAnswer hash message pk bits)) 3
          (leafBits (digestAnswer hash message pk bits)) 0 0) := by
  have hv := loaded_values hash message pk bits
  have h := ShrincsForsRefinement.result_node hash (loopStart hash message pk bits)
    (ShrincsLoadedInputs.loaded message pk bits) (digestAnswer hash message pk bits)
    (treeBits (digestAnswer hash message pk bits)) (leafBits (digestAnswer hash message pk bits))
    hv.machine hv.treeReg hv.leafReg hv.indices hv.input
  rw [loaded_signatures] at h
  exact h

shrincs_expr savedTree :=
  ((readMem {} ⟨none, 16776280⟩ ShrincsForsRootsHelper.frame.res.st.mem).getD (.c 0, [])).1

theorem frame_tree (s : MachineState) :
    (ShrincsForsRootsHelper.frame.res.toState s).getMem 16776280#64 = s.getReg .x8 :=
  Result.toState_getMem_of_read ShrincsForsRootsHelper.frame.res s
    (show readMem {} ⟨none, 16776280⟩ ShrincsForsRootsHelper.frame.res.st.mem =
      some (savedTree.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) savedTree)
    (by simp [Oblig.all])

theorem returned_tree (s : MachineState) (a : BitVec 256) :
    (ShrincsForsRootsReturn.returned s a).getReg .x8 = s.getReg .x8 := by
  have hr (t : MachineState) :
      (ShrincsForsRootsReturn.returnNode.res.toState t).getReg .x8 = t.getMem 16776280#64 := rfl
  rw [ShrincsForsRootsReturn.returned, hr]
  change ((((ShrincsForsRootsHelper.frame.res.toState s).setMem 16775608#64
    (a.extractLsb' 0 64)).setMem 16775616#64 (a.extractLsb' 64 64)).setMem
    16775624#64 (a.extractLsb' 128 64) |>.setMem
    16775632#64 (a.extractLsb' 192 64)).getMem 16776280#64 = _
  simpa (disch := decide) only [MachineState.getMem_setMem_ne] using frame_tree s

theorem returned_leaf (s : MachineState) (a : BitVec 256) :
    (ShrincsForsRootsReturn.returned s a).getReg .x9 = s.getReg .x9 := rfl

theorem compressed_tree (s : MachineState) (a : BitVec 256) :
    (ShrincsForsRootsReturn.returned (ShrincsForsCompression.called s) a).getReg .x8 = s.getReg .x8 :=
  (returned_tree _ a).trans rfl

theorem compressed_leaf (s : MachineState) (a : BitVec 256) :
    (ShrincsForsRootsReturn.returned (ShrincsForsCompression.called s) a).getReg .x9 = s.getReg .x9 :=
  (returned_leaf _ a).trans rfl

theorem result_position (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    (ShrincsForsExecution.result hash (loopStart hash message pk bits)).getReg .x8 =
      BitVec.ofNat 64 (digestParts (digestAnswer hash message pk bits)).idxTree.val ∧
    (ShrincsForsExecution.result hash (loopStart hash message pk bits)).getReg .x9 =
      BitVec.ofNat 64 (digestParts (digestAnswer hash message pk bits)).idxLeaf.val := by
  have hv := ShrincsForsRecoveredRoots.loop_values hash (ShrincsLoadedInputs.loaded message pk bits)
    (digestAnswer hash message pk bits) (treeBits (digestAnswer hash message pk bits))
    (leafBits (digestAnswer hash message pk bits)) 10 0 (loopStart hash message pk bits)
    (by decide) (loaded_values hash message pk bits)
  constructor
  · exact (compressed_tree _ _).trans (hv.treeReg.trans (tree_word _))
  · exact (compressed_leaf _ _).trans (hv.leafReg.trans (leaf_word _))

end ShrincsGolfCandidate.ShrincsForsLoaded
#print axioms ShrincsGolfCandidate.ShrincsForsLoaded.loaded_root
#print axioms ShrincsGolfCandidate.ShrincsForsLoaded.result_position
