import ShrincsGolfCandidate.ShrincsSignLayerSemanticEntry
import ShrincsGolfCandidate.ShrincsSignLayerRegisterFrames
import ShrincsGolfCandidate.ShrincsSignLayerSigningFrame
import ShrincsGolfCandidate.ShrincsSignLayerRecoveryInput
/-! Transport the signing input and completed signature fields through the compiled layer transition. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerSemanticAdvance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLayerInvariant (Invariant)
open ShrincsSignLayerSemanticEntry (Entry)
open ShrincsSignLayerNext (current next)
open ShrincsSignLayerSigning (trace)
open ShrincsSignRawXmssField (position)
open ShrincsSignForsRawSignature (signature)
open ShrincsSignSignaturePrefix (Prefix)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem prefix_signed (hash : Hash) (sk : SecretKey) (msg : Message) (l : Fin 5) (s : MachineState)
    (hs : Invariant l s) (h : Entry hash sk msg l s)
    (hSig : ShrincsSignatureMemory.xmss (trace hash l s).state l = (signature hash sk msg).hypertree[l.val]'l.isLt) : Prefix (signature hash sk msg) (l.val+1) (trace hash l s).state := by
  have low (p : Word) (hp : p.toNat < 2480+704*l.val) : (trace hash l s).state.getMem p = s.getMem p :=
    ShrincsSignLayerSigningFrame.whole_outside hash l s hs p (by have := l.isLt; omega) (Or.inl hp)
  exact ShrincsSignSignaturePrefix.add _ l _ (ShrincsSignSignaturePrefix.transfer _ l.val s _ h.prefix low)
    hSig

theorem next_regs (hash : Hash) (sk : SecretKey) (msg : Message) (k : Fin 4) (s : MachineState)
    (hs : Invariant (current k) s) (h : Entry hash sk msg (current k) s) :
    ShrincsSignLayerPositionValues.Registers (position hash sk msg (next k))
      (ShrincsSignLayerRecovery.result hash k (trace hash (current k) s).state) := by
  let pos := position hash sk msg (current k)
  let t := (trace hash (current k) s).state
  have ready := ShrincsSignLayerSigning.result_signed hash (current k) s hs
  let u := ShrincsSignXmssRecovery.result hash (ShrincsSignLayerRecovery.wots hash k t).state
  have registers (j : Fin 4) : u.getReg (ShrincsSignLayerRegisterFrames.reg j) = s.getReg (ShrincsSignLayerRegisterFrames.reg j) :=
    (ShrincsSignLayerRegisterFrames.recovered hash k t ready j).trans (ShrincsSignLayerRegisterFrames.signed hash (current k) s hs j)
  have hp : ShrincsSignLayerPositionValues.Registers pos u :=
    ⟨(registers 0).trans h.regs.layer,(registers 1).trans h.regs.tree,(registers 2).trans h.regs.leaf⟩
  have eq := ShrincsSignLayerSemanticEntry.layer_eq hash sk msg (current k)
  have hb : pos.layer.val+1 < 5 := by change (position hash sk msg (current k)).layer.val+1 < 5; rw [eq]; have := k.isLt; change k.val+1 < 5; omega
  have advance := ShrincsSignLayerPositionValues.next pos hb u hp
  have pe : position hash sk msg (next k) = pos.next hb :=
    SLHDSA.LayerPosition.atLayer_succ_eq_next ShrincsSha2.validated (ShrincsSignRawHypertreeField.parts hash sk msg) (current k) (by have := k.isLt; change k.val+1 < 5; omega)
  exact Eq.mpr (congrArg (fun p => ShrincsSignLayerPositionValues.Registers p (ShrincsSignLayerNext.result u)) pe) advance

theorem advance (hash : Hash) (sk : SecretKey) (msg : Message) (k : Fin 4) (s : MachineState)
    (hs : Invariant (current k) s) (h : Entry hash sk msg (current k) s)
    (hSig : ShrincsSignatureMemory.xmss (trace hash (current k) s).state (current k) = (signature hash sk msg).hypertree[(current k).val]'(current k).isLt)
    (hMsg : ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message (ShrincsSignLayerRecovery.result hash k (trace hash (current k) s).state)) = ShrincsSignRawXmssField.message hash sk msg (next k)) :
    Entry hash sk msg (next k) (ShrincsSignLayerRecovery.result hash k (trace hash (current k) s).state) := by
  let t := (trace hash (current k) s).state
  let u := ShrincsSignLayerRecovery.result hash k t
  have ready := ShrincsSignLayerSigning.result_signed hash (current k) s hs
  have recover (p : Word) (hp : p.toNat < 6000) : u.getMem p = t.getMem p := ShrincsSignLayerRecoveryInput.memory hash k t p hp
  have low (p : Word) (hp : p.toNat < 240) : u.getMem p = s.getMem p := (recover p (by omega)).trans
    (ShrincsSignLayerSigningFrame.whole_outside hash (current k) s hs p (by omega) (Or.inl (by omega)))
  refine ⟨next_regs hash sk msg k s hs h,ShrincsSignXmssPathEntryValues.next _,
    (ShrincsSignLayerRegisterFrames.next_kind hash k t ready).trans ((ShrincsSignLayerRegisterFrames.signed hash (current k) s hs 3).trans h.kind),
    hMsg,(ShrincsSignSignaturePrefix.seed_mem s u low).trans h.seed,?_⟩
  exact ShrincsSignSignaturePrefix.transfer _ (next k).val t u (prefix_signed hash sk msg (current k) s hs h hSig)
    (fun p hp => recover p (by have := k.isLt; change p.toNat < 2480+704*(k.val+1) at hp; omega))

theorem last (hash : Hash) (sk : SecretKey) (msg : Message) (s : MachineState) (hs : Invariant 4 s)
    (h : Entry hash sk msg 4 s)
    (hSig : ShrincsSignatureMemory.xmss (trace hash 4 s).state 4 = (signature hash sk msg).hypertree[4]) : Prefix (signature hash sk msg) 5 (ShrincsSignLayerTermination.terminal (trace hash 4 s).state) :=
  ShrincsSignSignaturePrefix.transfer _ 5 _ _ (prefix_signed hash sk msg 4 s hs h hSig)
    (fun p _ => ShrincsSignLayerRecoveryInput.terminal (trace hash 4 s).state p)

end ShrincsGolfCandidate.ShrincsSignLayerSemanticAdvance
#print axioms ShrincsGolfCandidate.ShrincsSignLayerSemanticAdvance.advance
#print axioms ShrincsGolfCandidate.ShrincsSignLayerSemanticAdvance.last
