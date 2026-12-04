import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireStep
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireNodes
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWireFields VerifyWireStep VerifyWirePayload

set_option maxHeartbeats 600000
set_option maxRecDepth 14000

private theorem public_outside (j : Fin 366) (i : Fin 180) :
    Outside (BitVec.ofNat 64 (80+8*j.val)) i.val (i.val+1) := by
  left;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];unfold startAt;omega

private theorem before (i j : Fin 180) (order : (j.val : Nat) < i.val) :
    Outside (slot j) i.val (i.val+1) ∧ Outside (slot j+8) i.val (i.val+1) ∧
    Outside (slot j+16) i.val (i.val+1) := by
  have a:=addresses j
  unfold Outside;rw [a.2.2.1,a.2.2.2.1,a.2.2.2.2];unfold startAt;omega

theorem runPrefix (w : Wire.Signature) (n : Nat) (bound : n≤180) (s : MachineState)
    (initial : Loop s 0) (pub : PublicWords s w) :
    ∃ k c t,Steps Images.verifyImage s k c t ∧ k≤77*n ∧ c≤77*n ∧ Loop t n ∧ PublicWords t w ∧
      (∀ j : Fin 180, j.val<n → At t (Wire.rawView w) j) ∧
      (∀ a : Word,Outside a 0 n → t.getMem a=s.getMem a) := by
  induction n with
  | zero => exact ⟨0,0,s,.refl s,by decide,by decide,initial,pub,fun _ h=>by omega,fun _ _=>rfl⟩
  | succ n ih =>
    let i : Fin 180:=⟨n,by omega⟩
    obtain ⟨k,c,t,all,hk,hc,lp,pw,rows,frame⟩:=ih (by omega)
    obtain ⟨ks,cs,u,step,hks,hcs,nu,node,no⟩:=VerifyWireStep.run t w i lp pw
    refine ⟨_,_,u,all.trans step,by omega,by omega,nu,?_,?_,?_⟩
    · intro j;exact (no _ (public_outside j i)).trans (pw j)
    · intro j small
      by_cases eq : j.val=n
      · exact (Fin.ext (show j.val=i.val from eq)) ▸ node
      · have lt : (j.val : Nat) < i.val:=by dsimp [i];omega
        obtain ⟨a,b,c⟩:=before i j lt
        obtain ⟨lo,hi,top⟩:=rows j lt
        exact ⟨(no _ a).trans lo,(no _ b).trans hi,(no _ c).trans top⟩
    · intro a outside
      have hull : Outside a i.val (i.val+1) ∧ Outside a 0 n := by
        unfold Outside startAt at outside ⊢;dsimp only [i];omega
      exact (no a hull.1).trans (frame a hull.2)

theorem run (w : Wire.Signature) (s : MachineState) (initial : Loop s 0) (pub : PublicWords s w) :
    ∃ k c t,Steps Images.verifyImage s k c t ∧ k≤13860 ∧ c≤13860 ∧ Loop t 180 ∧ PublicWords t w ∧
      (∀ j : Fin 180,At t (Wire.rawView w) j) ∧ (∀ a,Outside a 0 180→t.getMem a=s.getMem a) := by
  obtain ⟨k,c,t,steps,hk,hc,lp,pw,rows,frame⟩:=runPrefix w 180 (by decide) s initial pub
  exact ⟨k,c,t,steps,hk,hc,lp,pw,fun j=>rows j j.isLt,frame⟩

end ShrincsGolfCandidate.Sparse2928.VerifyWireNodes
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWireNodes.run
