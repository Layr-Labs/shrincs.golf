import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperResume
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperFlight
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

def stepsCap (l:Fin 4):Nat:=stepBound l+7
def cyclesCap (l:Fin 4):Nat:=cycleBound l+7

def Contract (l:Fin 4) : Prop :=
  ∀ (ans:Tape) (idx:Nat) (s:MachineState) (p:Wire.Decoded) (pk:PublicKey) (pos:Fin (2^36))
    (root:Node129), State s p pk pos l root →
    let f:=flight ans p pos (fromLayer l) idx root
    ∃ k c t,Trace Images.verifyImage ans idx s k c f.blocks f.queries t ∧
        k≤allowed stepsCap (fromLayer l)+112 ∧ c≤allowed cyclesCap (fromLayer l)+112 ∧
        fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧
        t.getReg .x10=(if verdict pk f.root then 0 else 1)

attribute [local irreducible] result fromLayer flight verdict allowed rate stepBound cycleBound

private theorem inductiveStep (l:Fin 4) (recur : ∀ j:Fin 4, j.val=l.val+1→Contract j) : Contract l :=by
  intro ans idx s p pk pos root h
  intro f
  obtain ⟨k0,c0,z,first,kB,cB,post⟩:=one ans idx s p pk pos l root h
  let tail:=if q:l.val+1<4 then fromLayer ⟨l.val+1,q⟩ else []
  have shape:fromLayer l=l::tail:=order l
  have sCost:allowed stepsCap (fromLayer l)=stepBound l+7+allowed stepsCap tail:=by
    rw [shape];simp only [allowed,List.map_cons,List.sum_cons,stepsCap,cyclesCap]
  have cCost:allowed cyclesCap (fromLayer l)=cycleBound l+7+allowed cyclesCap tail:=by
    rw [shape];simp only [allowed,List.map_cons,List.sum_cons,stepsCap,cyclesCap]
  cases outcome:result ans idx p pos l root with
  | none=>
    rw [outcome] at first post
    obtain ⟨pc,st,ret⟩:=post
    obtain ⟨k,c,t,finish,kb,cb,halt,se,rr⟩:=VerifyTail.run z pc ret false st
    have ff:f=⟨none,1,1⟩:=by unfold f;rw [shape,flight,outcome]
    rw [ff];exact ⟨_,_,_,first.trans (Trace.ofSteps finish),by omega,by omega,halt,se,by simpa [verdict] using rr⟩
  | some x=>
    rw [outcome] at first post
    obtain ⟨seven,exit⟩:=resume z p pk pos l x post
    have through:=first.trans (Trace.ofSteps seven)
    let u:=again.res.toState z
    have ps:Trace Images.verifyImage ans idx s (7+k0) (c0+7) (rate true l) (rate false l) u:=by
      simpa only [Option.isSome_some,Bool.true_eq,if_true,Nat.add_zero] using through
    by_cases nx:l.val+1<4
    · let j:Fin 4:=⟨l.val+1,nx⟩
      rw [dif_pos nx] at exit
      obtain ⟨k,c,t,path,kb,cb,halt,se,ret⟩:=recur j rfl ans (idx+rate false l) u p pk pos x exit
      let rest:=flight ans p pos (fromLayer j) (idx+rate false l) x
      have tl:tail=fromLayer j:=dif_pos nx
      have ff:f=⟨rest.root,rate true l+rest.blocks,rate false l+rest.queries⟩:=by unfold f;rw [shape,tl,flight,outcome]
      rw [tl] at sCost cCost
      rw [ff]
      exact ⟨_,_,_,ps.trans path,by omega,by omega,halt,se,ret⟩
    · rw [dif_neg nx] at exit
      obtain ⟨pc,pub,lo,hi⟩:=exit
      obtain ⟨k,c,t,path,kb,cb,halt,se,ret⟩:=VerifyKeyCompare.finish u p pk x pc pub lo hi
      have tl:tail=[]:=dif_neg nx
      have ff:f=⟨some x,rate true l,rate false l⟩:=by unfold f;rw [shape,tl,flight,outcome];simp [flight]
      have verdictEq:(if verdict pk (some x) then (0:Word) else 1)=(if Spec.packNode16 (node129To128 x)=pk then 0 else 1):=by
        simp [verdict]
      rw [ff]
      exact ⟨_,_,_,by simpa only [Nat.add_zero] using ps.trans (Trace.ofSteps path),by omega,by omega,halt,se,ret.trans verdictEq.symm⟩

private theorem strong (n:Nat) : ∀ l:Fin 4, 4-l.val=n→Contract l := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l eq
    apply inductiveStep l
    intro j succ
    exact ih (4-j.val) (by omega) j rfl

theorem run (ans:Tape) (idx:Nat) (s:MachineState) (p:Wire.Decoded) (pk:PublicKey) (pos:Fin (2^36))
    (l:Fin 4) (root:Node129) (h:State s p pk pos l root):
    let f:=flight ans p pos (fromLayer l) idx root
    ∃ k c t,Trace Images.verifyImage ans idx s k c f.blocks f.queries t ∧
        k≤allowed stepsCap (fromLayer l)+112 ∧ c≤allowed cyclesCap (fromLayer l)+112 ∧
        fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧
        t.getReg .x10=(if verdict pk f.root then 0 else 1):=
  strong (4-l.val) l rfl ans idx s p pk pos root h

end ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop.run
