import ShrincsGolfCandidate.ShrincsSignForsSignatureValues
import ShrincsGolfCandidate.ShrincsSignForsStoreMemory
import ShrincsGolfCandidate.ShrincsSignPrefixRefinement
import ShrincsGolfCandidate.ShrincsSignForsEntry
import ShrincsGolfCandidate.ShrincsLegacyKeygenShiftedWord
/-! The signing decoder retains the contract secret and stores the reference randomizer. -/
namespace ShrincsGolfCandidate.ShrincsSignForsDecodeInputs
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignLoadedInputs (loaded)
open ShrincsLegacyKeygenShiftedWord (copyWord copyWord_eval)
open ShrincsSignForsSignatureValues (nodeAt)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

private theorem decode_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignForsEntry.prepare.res.toState s).getMem addr = s.getMem addr := by
  apply ShrincsForsAuthInputMemory.preserves_input _ _ s addr ha
  shrincs_eval

private theorem digest_input (hash : Hash) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignDigestFrame.result hash s).getMem addr = (ShrincsSignDigestFrame.prepare.res.toState s).getMem addr := by
  have ne (w : Word) (hw : 6000 ≤ w.toNat) : addr ≠ w := by intro he; subst addr; omega
  let a := ShrincsSignDigestFrame.answer hash s
  change (((ShrincsSignDigestFrame.prepare.res.toState s).setMem 16776208#64 (a.extractLsb' 0 64)).setMem
    16776216#64 (a.extractLsb' 64 64) |>.setMem 16776224#64 (a.extractLsb' 128 64) |>.setMem
    16776232#64 (a.extractLsb' 192 64)).getMem addr = _
  rw [MachineState.getMem_setMem_ne (ne 16776232#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16776224#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16776216#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16776208#64 (by decide))]

theorem input (hash : Hash) (s : MachineState) (addr : Word) (ha : addr.toNat < 224) :
    (ShrincsSignForsEntry.result hash s).getMem addr = s.getMem addr := by
  let r := ShrincsSignMessageHashExecution.randomizer hash s
  have h : (ShrincsSignDigestFrame.prepare.res.toState r).getMem addr = r.getMem addr := by
    apply ShrincsSignForsStoreMemory.preserves_outside _ 224 _ r addr (by omega) (Or.inl ha)
    shrincs_eval
  exact (decode_input _ addr (by omega)).trans ((digest_input hash r addr (by omega)).trans
    (h.trans ((ShrincsSignPrefixValues.after_input _ _ addr (by omega)).trans
      (ShrincsSignInputTree.root hash s addr (by omega)))))

theorem seed (hash : Hash) (sk : SecretKey) (msg : Message) :
    ShrincsSignChainResult.seed (ShrincsSignForsEntry.result hash (loaded sk msg)) =
      ShrincsCompact.secretSeed sk := by
  have h : ShrincsSignChainResult.seed (ShrincsSignForsEntry.result hash (loaded sk msg)) =
      ShrincsSignChainResult.seed (loaded sk msg) := by
    unfold ShrincsSignChainResult.seed
    rw [input _ _ 136#64 (by decide), input _ _ 128#64 (by decide)]
  exact h.trans (ShrincsSignRootRefinement.loaded_seed sk msg)

private def outputExpr (i : Fin 2) : E :=
  copyWord (.ld (.c (BitVec.ofNat 64 (224+8*i.val))))
    (copyWord (.ld (.c (BitVec.ofNat 64 (16776248+8*i.val)))) (.ld (.c (BitVec.ofNat 64 (16776344+8*i.val)))))

private theorem output_word (s : MachineState) (i : Fin 2) :
    (ShrincsSignDigestFrame.prepare.res.toState s).getMem (BitVec.ofNat 64 (224+8*i.val)) =
      s.getMem (BitVec.ofNat 64 (16776344+8*i.val)) := by
  have h : readMem {} ⟨none, BitVec.ofNat 64 (224+8*i.val)⟩ ShrincsSignDigestFrame.prepare.res.st.mem =
      some (outputExpr i,[]) := by fin_cases i <;> shrincs_kernel_rfl
  have hr := Result.toState_getMem_of_read ShrincsSignDigestFrame.prepare.res s h (by simp [Oblig.all])
  change (ShrincsSignDigestFrame.prepare.res.toState s).getMem (BitVec.ofNat 64 (224+8*i.val)) = (outputExpr i).eval s at hr
  rw [hr, outputExpr, copyWord_eval, copyWord_eval]
  rfl

theorem randomizer (hash : Hash) (sk : SecretKey) (msg : Message) :
    nodeAt (ShrincsSignForsEntry.result hash (loaded sk msg)) 224 =
      (ShrincsWotsSecurity.rawPrimitives hash).PRFmsg (ShrincsCompact.randomizerSeed sk)
        ShrincsCompact.zeroRandomizer (ShrincsBytes.unpack msg).toList := by
  let r := ShrincsSignMessageHashExecution.randomizer hash (loaded sk msg)
  have hw (i : Fin 2) :
      (ShrincsSignForsEntry.result hash (loaded sk msg)).getMem (BitVec.ofNat 64 (224+8*i.val)) =
      r.getMem (BitVec.ofNat 64 (16776344+8*i.val)) := by
    have ha : (BitVec.ofNat 64 (224+8*i.val)).toNat < 6000 := by fin_cases i <;> decide
    exact (decode_input _ _ ha).trans ((digest_input hash r _ ha).trans (output_word r i))
  have h := congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v)
    (congrArg₂ (fun hi lo : Word => hi ++ lo) (hw 1) (hw 0))
  exact h.trans (ShrincsSignPrefixRefinement.randomizer_value hash sk msg)
end ShrincsGolfCandidate.ShrincsSignForsDecodeInputs
#print axioms ShrincsGolfCandidate.ShrincsSignForsDecodeInputs.seed
#print axioms ShrincsGolfCandidate.ShrincsSignForsDecodeInputs.randomizer
