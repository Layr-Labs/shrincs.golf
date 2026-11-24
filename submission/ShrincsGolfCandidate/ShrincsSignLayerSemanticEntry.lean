import ShrincsGolfCandidate.ShrincsSignLoadedFirstXmss
import ShrincsGolfCandidate.ShrincsSignForsRecoveryInput
import ShrincsGolfCandidate.ShrincsSignSignaturePrefix
/-! The exact reference values and emitted signature prefix at each XMSS layer entry. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerSemanticEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLoadedInputs (loaded)
open ShrincsSignRawXmssField (position)
open ShrincsSignForsRawSignature (signature)
open ShrincsSignChainResult (seed)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

structure Entry (hash : Hash) (sk : SecretKey) (msg : Message) (l : Fin 5) (s : MachineState) : Prop where
  regs : ShrincsSignLayerPositionValues.Registers (position hash sk msg l) s
  entry : ShrincsSignXmssPathEntryValues.Entry s
  kind : s.getReg .x22 = 5
  message : ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message s) = ShrincsSignRawXmssField.message hash sk msg l
  seed : ShrincsSignChainResult.seed s = ShrincsCompact.secretSeed sk
  «prefix» : ShrincsSignSignaturePrefix.Prefix (signature hash sk msg) l.val s

theorem first (hash : Hash) (sk : SecretKey) (msg : Message) : Entry hash sk msg 0
    (ShrincsSignForsRecovery.result hash (loaded sk msg)) := by
  let s := loaded sk msg
  let e := ShrincsSignForsEntry.result hash s
  let g := ShrincsSignForsGeneration.result hash s
  let t := ShrincsSignForsRecovery.result hash s
  have hg (p : Word) (hp : p.toNat < 240) : g.getMem p = e.getMem p :=
    ShrincsSignForsGenerationMemory.generation_outside hash 10 0 e p (by omega) (Or.inl (by simpa using hp))
  have hr (p : Word) (hp : p.toNat < 6000) : t.getMem p = g.getMem p := ShrincsSignForsRecoveryInput.memory hash g p hp
  obtain ⟨he,hp,hk,hm⟩ := ShrincsSignLoadedFirstXmss.entry hash sk msg
  refine ⟨hp,he,hk,hm,?_,?_⟩
  · exact (ShrincsSignSignaturePrefix.seed_mem g t (fun p hp => hr p (by omega))).trans
      ((ShrincsSignSignaturePrefix.seed_mem e g hg).trans (ShrincsSignForsDecodeInputs.seed hash sk msg))
  · have hf := ShrincsSignForsGeneratedFields.fors hash sk msg
    have pref : ShrincsSignSignaturePrefix.Prefix (signature hash sk msg) 0 g := by
      refine ⟨ShrincsSignForsGeneratedFields.randomness hash sk msg,?_,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
      intro j
      let f (k : Fin 10) := ShrincsSignatureMemory.forsTree g k
      have projection (v : Vector (SLHDSA.ForsTreeSigCore ShrincsSha2.params ShrincsSha2.primitives.core) 10) (eqv : Vector.ofFn f = v) : f j = v.get j := by
        subst v
        simp only [Vector.get,Vector.toArray_ofFn,Array.getElem_ofFn,Fin.eta]
        exact congrArg f (Fin.ext rfl)
      exact projection (signature hash sk msg).fors hf

    exact ShrincsSignSignaturePrefix.transfer _ 0 g t pref (fun p hp => hr p (by omega))

theorem layer_eq (hash : Hash) (sk : SecretKey) (msg : Message) (l : Fin 5) : (position hash sk msg l).layer = l :=
  Fin.ext (SLHDSA.LayerPosition.atLayer_layer_val ShrincsSha2.validated (ShrincsSignRawHypertreeField.parts hash sk msg) l)
end ShrincsGolfCandidate.ShrincsSignLayerSemanticEntry
#print axioms ShrincsGolfCandidate.ShrincsSignLayerSemanticEntry.first
