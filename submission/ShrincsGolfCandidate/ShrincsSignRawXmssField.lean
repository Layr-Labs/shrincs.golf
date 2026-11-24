import ShrincsGolfCandidate.ShrincsSignRawHypertreeField
/-! Each layer of the raw reference signature signs the FORS key or the preceding XMSS root. -/
namespace ShrincsGolfCandidate.ShrincsSignRawXmssField
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SLHDSA
open ShrincsSignRawHypertreeField (parts)
open ShrincsSignForsRawSignature (signature)
open ShrincsSha2 (validated)
open ShrincsWotsSecurity (rawPrimitives)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

def position (hash : Hash) (sk : SecretKey) (msg : Message) (i : Fin 5) :=
  LayerPosition.atLayer validated (parts hash sk msg) i

def message (hash : Hash) (sk : SecretKey) (msg : Message) (i : Fin 5) : ShrincsSha2.Node :=
  if i.val = 0 then ShrincsSignRawHypertreeField.message hash sk msg else
    xmssRoot (rawPrimitives hash) (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed
      (position hash sk msg ⟨i.val-1,by have := i.isLt; omega⟩).toAdrs

theorem message_next (hash : Hash) (sk : SecretKey) (msg : Message) (i : Fin 4) :
    message hash sk msg ⟨i.val+1,by omega⟩ = xmssRoot (rawPrimitives hash) (ShrincsCompact.secretSeed sk)
      ShrincsMachine.publicSeed (position hash sk msg ⟨i.val,by omega⟩).toAdrs := by simp [message]

private theorem tail_field (hash : Hash) (sk : SecretKey) (msg : Message) (n : Nat) (i : Fin 5)
    (remaining : (position hash sk msg i).layer.val+n = 5) (k : Fin n) :
    (GeneralHypertree.signFromPosition validated (rawPrimitives hash) (ShrincsCompact.secretSeed sk)
      ShrincsMachine.publicSeed false (position hash sk msg i) n remaining (message hash sk msg i))[k.val]'k.isLt =
    let j : Fin 5 := ⟨i.val+k.val,by have hi : (position hash sk msg i).layer.val = i.val := LayerPosition.atLayer_layer_val _ _ _; omega⟩
    xmssSign (rawPrimitives hash) (message hash sk msg j) (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed
      (position hash sk msg j).toAdrs (position hash sk msg j).leaf.val := by
  have hi : (position hash sk msg i).layer.val = i.val := LayerPosition.atLayer_layer_val _ _ _
  induction n using Nat.twoStepInduction generalizing i with
  | zero => exact Fin.elim0 k
  | one => fin_cases k; rfl
  | more n _ ih =>
    rw [GeneralHypertree.signFromPosition]
    by_cases hk : k.val = 0
    · have h : k = 0 := Fin.ext hk
      subst k
      simp only [Fin.val_zero, Vector.getElem_insertIdx_self, Nat.add_zero]
    · let next : Fin 5 := ⟨i.val+1,by omega⟩
      let rest : Fin (n+1) := ⟨k.val-1,by omega⟩
      have ni : (position hash sk msg next).layer.val = next.val := LayerPosition.atLayer_layer_val _ _ _
      have nh : (position hash sk msg next).layer.val+(n+1)=5 := by rw [ni]; change i.val+1+(n+1)=5; omega
      have nxt : (position hash sk msg i).next (by omega) = position hash sk msg next :=
        (LayerPosition.atLayer_succ_eq_next validated (parts hash sk msg) i (by omega)).symm
      have hm : message hash sk msg next = xmssRoot (rawPrimitives hash) (ShrincsCompact.secretSeed sk)
          ShrincsMachine.publicSeed (position hash sk msg i).toAdrs := message_next hash sk msg ⟨i.val,by omega⟩
      have he := ih next nh rest ni
      dsimp only at he ⊢
      rw [Vector.getElem_insertIdx_of_gt (by omega) (by omega),xmssPkFromSig_xmssSign _ _ _ _ _ _ (position hash sk msg i).leaf.isLt,← hm]
      have eqPos {p q : LayerPosition validated} (hh : p = q) (hp : p.layer.val+(n+1)=5) (hq : q.layer.val+(n+1)=5) :
          GeneralHypertree.signFromPosition validated (rawPrimitives hash) (ShrincsCompact.secretSeed sk)
            ShrincsMachine.publicSeed false p (n+1) hp (message hash sk msg next) =
          GeneralHypertree.signFromPosition validated (rawPrimitives hash) (ShrincsCompact.secretSeed sk)
            ShrincsMachine.publicSeed false q (n+1) hq (message hash sk msg next) := by subst q; rfl
      have kj : (⟨next.val+rest.val,by dsimp [next,rest]; omega⟩ : Fin 5) =
          ⟨i.val+k.val,by omega⟩ := Fin.ext (by dsimp [next,rest]; omega)
      exact ((congrArg (fun v => v[rest.val]'rest.isLt) (eqPos nxt _ nh)).trans he).trans
        (congrArg (fun j => xmssSign (rawPrimitives hash) (message hash sk msg j) (ShrincsCompact.secretSeed sk)
          ShrincsMachine.publicSeed (position hash sk msg j).toAdrs (position hash sk msg j).leaf.val) kj)

theorem layer (hash : Hash) (sk : SecretKey) (msg : Message) (i : Fin 5) :
    (signature hash sk msg).hypertree[i.val]'i.isLt =
    ShrincsFullOracle.FixedAnswer.originalXmss ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash)
      (xmssSign (rawPrimitives hash) (message hash sk msg i) (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed
        (position hash sk msg i).toAdrs (position hash sk msg i).leaf.val) := by
  let v := GeneralHypertree.sign validated (rawPrimitives hash) (ShrincsSignRawHypertreeField.message hash sk msg)
    (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed (parts hash sk msg)
  have hs := congrArg (fun (xs : SLHDSA.HtSigCore ShrincsSha2.params ShrincsSha2.primitives.core) => xs[i.val]'i.isLt)
    (ShrincsSignRawHypertreeField.hypertree_field hash sk msg)
  refine hs.trans ?_
  refine (Vector.getElem_map _ (xs := v) i.isLt).trans ?_
  apply congrArg (ShrincsFullOracle.FixedAnswer.originalXmss ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash))
  have hv := GeneralHypertree.sign_eq_signFromPosition validated (rawPrimitives hash)
    (ShrincsSignRawHypertreeField.message hash sk msg) (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed (parts hash sk msg)
  have h0 := tail_field hash sk msg 5 0 rfl i
  have hi : (⟨(0 : Fin 5).val+i.val,by omega⟩ : Fin 5) = i := Fin.ext (Nat.zero_add i.val)
  have hm : message hash sk msg 0 = ShrincsSignRawHypertreeField.message hash sk msg := rfl
  have hp : position hash sk msg 0 = LayerPosition.initial validated (parts hash sk msg) := rfl
  change (GeneralHypertree.signFromPosition validated (rawPrimitives hash) (ShrincsCompact.secretSeed sk)
    ShrincsMachine.publicSeed false (LayerPosition.initial validated (parts hash sk msg)) 5 rfl
    (ShrincsSignRawHypertreeField.message hash sk msg))[i.val]'i.isLt = _ at h0
  exact (congrArg (fun v => v[i.val]'i.isLt) hv).trans (h0.trans (congrArg (fun j => xmssSign (rawPrimitives hash)
    (message hash sk msg j) (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed (position hash sk msg j).toAdrs
    (position hash sk msg j).leaf.val) hi))
end ShrincsGolfCandidate.ShrincsSignRawXmssField
#print axioms ShrincsGolfCandidate.ShrincsSignRawXmssField.layer
