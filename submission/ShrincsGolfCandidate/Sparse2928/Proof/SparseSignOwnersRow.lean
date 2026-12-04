import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnersLoop
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnersIdeal
namespace ShrincsGolfCandidate.Sparse2928.SignOwnersRow
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign VerifyForestRows
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
local instance (a:Word):Decidable (SignOwnerConfig.lasting a):=by unfold SignOwnerConfig.lasting SignOwnerConfig.safe;infer_instance
private theorem select (target:Fin 256) (out:Option Label) (n:Nat) (f:Nat→Option Label)
    (h:∀ j,j<256→f j=(if j=target.val then out else none)) (small:n ≤ 256):
    SignGuardNodes.opening f n=if target.val<n then out else none:=by
  induction n with
  | zero=>simp [SignGuardNodes.opening]
  | succ n ih=>
    rw [SignGuardNodes.opening,ih (by omega),h n (by omega)]
    by_cases eq:n=target.val
    · rw [if_pos eq,if_neg (by omega : ¬target.val<n),if_pos (by omega : target.val<n+1)]
      cases out <;> rfl
    · rw [if_neg eq,Option.orElse_none];by_cases b:target.val<n <;> simp [b,show target.val<n+1 ↔ target.val<n by omega]
theorem run : Contract:=by
  intro h off s sk co r src base dig edge who result
  let n:=(SignOwnerConfig.count r).val
  let f:=native h off sk co r src
  let key:=chosen co r
  have small:n ≤ 256:=by have:=(SignOwnerConfig.count r).isLt;dsimp [n];omega
  have used:key.val<n:=chosen_lt co r
  have pair:=value_single h sk co r src
  change (∀i:Fin 256,i.val<n→ result.1 i.val=(single h sk co r src i).1) ∧ result.2=(single h sk co r src key).2 at pair
  have law (i:Fin 256): (f i).plane 0=(single h sk co r src i).1 ∧ (single h sk co r src i).2.length=depth r.val+1 ∧
      ∀ z,(f i).values z=SignGuardIdeal.slice r (i.val=key.val) (single h sk co r src i).2 z:=
    single_model h (off+SignOwnerMeaning.price r*i.val) sk co r src i
  obtain ⟨t,k,c,path,kl,cl,state⟩:=loop h off s sk co r src base n (by rfl)
  change Progress s t r n f at state
  have fixed:SignRowStart.Fixed t:=⟨
    (state.frame.regs _ rfl).trans base.fixed.chain,(state.frame.regs _ rfl).trans base.fixed.hash,state.reader,
    (state.frame.regs _ rfl).trans base.fixed.bitbase,(state.frame.regs _ rfl).trans base.fixed.output,(state.frame.regs _ rfl).trans base.fixed.scratch,
    (state.frame.mem _ (by decide)).trans base.fixed.savedReader,(state.frame.mem _ (by decide)).trans base.fixed.savedSig,
    (state.frame.mem _ (by decide)).trans base.fixed.rootDst,(state.frame.mem _ (by decide)).trans base.fixed.key,
    (state.frame.mem _ (by decide)).trans base.fixed.returnPc⟩
  obtain ⟨_,cfg⟩:=base.config
  have next:SignRowAdvance.Input t r:=⟨state.pc.trans (if_pos rfl),(state.frame.regs _ rfl).trans base.stack,fixed,
    (state.frame.mem _ (by decide)).trans dig,(state.frame.mem _ (by decide)).trans edge,(state.frame.mem _ (by decide)).trans who,
    (state.frame.mem _ (by decide)).trans cfg.tagCopy,(state.frame.mem _ (by decide)).trans cfg.org,(state.frame.mem _ (by decide)).trans cfg.row⟩
  have read (i:Fin 180):SignGuardNodes.opening (active f i) n=SignGuardIdeal.slice r True result.2 i:=by
    rw [select key (SignGuardIdeal.slice r True result.2 i) n _ _ small,if_pos used]
    intro j hj
    let ix:Fin 256:=⟨j,hj⟩
    change (if b:j<256 then (f ⟨j,b⟩).values i else none)=_
    rw [dif_pos hj,show (f ix).values i=_ from (law ix).2.2 i]
    by_cases eq:j=key.val
    · have e:ix=key:=Fin.ext eq
      rw [if_pos eq,←e,pair.2,←e];simp [SignGuardIdeal.slice]
    · have ne:ix.val≠key.val:=eq
      simp [eq,ne,SignGuardIdeal.slice]
  refine ⟨t,k,c,path.costs rfl rfl (Nat.mul_comm _ _) (Nat.mul_comm _ _),kl,cl,next,?_,?_,?_,state.frame.mem⟩
  · intro i inside
    rw [pair.1 i inside,←(law i).1];exact state.cells i inside
  · rw [pair.2];exact (law key).2.1
  · have e : (fun i=>SignGuardNodes.opening (active f i) n) = SignGuardIdeal.slice r True result.2 := funext read
    exact e ▸ state.saved
end ShrincsGolfCandidate.Sparse2928.SignOwnersRow
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnersRow.run
