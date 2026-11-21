import ShrincsGolfCandidate.ShrincsHypertreeRefinement

/-! Whole hypertree recovery uses the signature supplied to the compiled verifier. -/
namespace ShrincsGolfCandidate.ShrincsHypertreeLoaded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthStep (currentNode)
open ShrincsLayerRefinement (signature publicPrimitives)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def signatureVector (s : MachineState) :
    SLHDSA.HtSigCore ShrincsSha2.params ShrincsSha2.primitives.core :=
  Vector.ofFn (signature s)

theorem setup_node (s : MachineState) :
    currentNode (ShrincsHypertreeEntry.setup.res.toState s) = currentNode s := rfl

theorem setup_tree (s : MachineState) :
    (ShrincsHypertreeEntry.setup.res.toState s).getReg .x8 = s.getReg .x8 := rfl

theorem setup_leaf (s : MachineState) :
    (ShrincsHypertreeEntry.setup.res.toState s).getReg .x9 = s.getReg .x9 := rfl

theorem initial_signatures (s : MachineState) (parts : SLHDSA.DigestParts ShrincsSha2.params) :
    ShrincsHypertreeStep.signatures s (SLHDSA.LayerPosition.initial ShrincsSha2.validated parts)
      5 (by rfl) = signatureVector s := by
  unfold ShrincsHypertreeStep.signatures signatureVector
  apply congrArg Vector.ofFn
  funext i
  apply congrArg (signature s)
  apply Fin.ext
  simp only [SLHDSA.LayerPosition.initial_layer_val, Nat.zero_add]

theorem trace_root (hash : Hash) (s source : MachineState)
    (parts : SLHDSA.DigestParts ShrincsSha2.params)
    (ht : s.getReg .x8 = BitVec.ofNat 64 parts.idxTree.val)
    (hl : s.getReg .x9 = BitVec.ofNat 64 parts.idxLeaf.val)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = source.getMem a) :
    ShrincsBytes.unpack (currentNode (ShrincsHypertreeEntry.trace hash s).state) =
      SLHDSA.GeneralHypertree.pkFromSig ShrincsSha2.validated (publicPrimitives hash)
        (ShrincsBytes.unpack (currentNode s)) (signatureVector source) ShrincsMachine.publicSeed parts := by
  have hm' : ∀ a : Word, a.toNat < 6000 →
      (ShrincsHypertreeEntry.setup.res.toState s).getMem a = source.getMem a := by
    intro a ha
    exact (ShrincsHypertreeInputMemory.setup_input s a ha).trans (hm a ha)
  have h := ShrincsHypertreeRefinement.loop_root hash source 5
    (ShrincsHypertreeEntry.setup.res.toState s)
    (SLHDSA.LayerPosition.initial ShrincsSha2.validated parts) (by rfl)
    ((setup_tree s).trans ht) ((setup_leaf s).trans hl) hm'
  rw [setup_node, initial_signatures] at h
  have href := SLHDSA.GeneralHypertree.pkFromSig_eq_recoverFromPosition
    ShrincsSha2.validated (publicPrimitives hash) (ShrincsBytes.unpack (currentNode s))
    (signatureVector source) ShrincsMachine.publicSeed parts
  exact h.trans href.symm

theorem loaded_signatures (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    signatureVector (ShrincsLoadedInputs.loaded message pk bits) =
      (ShrincsSignatureSlices.decode bits).hypertree := by
  apply Vector.ext
  intro i hi
  simp only [signatureVector, Vector.getElem_ofFn]
  exact ShrincsSignatureMemory.xmss_loaded message pk bits ⟨i, hi⟩

theorem loaded_root (hash : Hash) (s : MachineState) (message : Message)
    (pk : PublicKey) (bits : Bytes 5776) (parts : SLHDSA.DigestParts ShrincsSha2.params)
    (ht : s.getReg .x8 = BitVec.ofNat 64 parts.idxTree.val)
    (hl : s.getReg .x9 = BitVec.ofNat 64 parts.idxLeaf.val)
    (hm : ∀ a : Word, a.toNat < 6000 →
      s.getMem a = (ShrincsLoadedInputs.loaded message pk bits).getMem a) :
    ShrincsBytes.unpack (currentNode (ShrincsHypertreeEntry.trace hash s).state) =
      SLHDSA.GeneralHypertree.pkFromSig ShrincsSha2.validated (publicPrimitives hash)
        (ShrincsBytes.unpack (currentNode s)) (ShrincsSignatureSlices.decode bits).hypertree
        ShrincsMachine.publicSeed parts := by
  have h := trace_root hash s (ShrincsLoadedInputs.loaded message pk bits) parts ht hl hm
  rw [loaded_signatures] at h
  exact h

end ShrincsGolfCandidate.ShrincsHypertreeLoaded
#print axioms ShrincsGolfCandidate.ShrincsHypertreeLoaded.loaded_root
