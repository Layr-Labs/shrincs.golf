import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardState
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignTree
namespace ShrincsGolfCandidate.Sparse2928.SignGuardClimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

def iterate (ans:Tape) (atCall l i j mark:Nat) (addr:Word) (step:Nat) (x:Node129) : Nat→Node129×Option Node129
  | 0 => (x,selection mark step x)
  | n+1 =>
    let a:=loNode129 (ans atCall (Frames.stepRequest 3 l i j step addr x))
    let t:=iterate ans (atCall+1) l i j mark addr (step+1) a n
    (t.1,t.2.orElse (fun _=>selection mark step x))

theorem run (ans:Tape) (atCall l i j mark:Nat) (addr:Word) (start n:Nat) (x:Node129)
    (s:MachineState) (slot:Fin 180) (hl:l<11) (hi:i<16) (hj:j<5) (hm:mark<72)
    (bound:start+n≤11) (pc:s.pc=0x1dcc) (h:State s slot l i j start n mark addr x) :
    let dstVal:=iterate ans atCall l i j mark addr start x n
    ∃ t k c,Trace Images.signImage ans atCall s k c n n t ∧ k≤28*n+5 ∧ c≤157*n+5 ∧ t.pc=0x1d58 ∧
      Values t l i j (start+n) addr dstVal.1 ∧ Effect s t slot dstVal.2 := by
  induction n generalizing atCall start x s with
  | zero =>
    obtain ⟨u,k,pre,kb,upc,p⟩:=beforeGate s slot l i j start 0 mark addr x h pc hm (by omega)
    have f:=h.pass p
    obtain ⟨test,last,regs,mem⟩:=lastGate u upc
    have pg : (ifLast.res.toState u).pc=0x1d58:=by rw [last,f.todo];rfl
    let v:=ifLast.res.toState u
    have trail:Passage u v slot none:=⟨regs,fun a _=>mem a,⟨fun r _=>regs r,fun a _ _=>mem a,fun q=>mem _⟩⟩
    refine ⟨v,_,_,Trace.ofSteps (pre.trans test),by omega,by omega,pg,(f.pass trail).toValues,?_⟩
    exact p.effect.trans trail.effect
  | succ n ih =>
    obtain ⟨u,k,pre,kb,upc,p⟩:=beforeGate s slot l i j start (n+1) mark addr x h pc hm (by omega)
    have f:=h.pass p
    obtain ⟨test,last,regs,mem⟩:=lastGate u upc
    let v:=ifLast.res.toState u
    have nz:W (n+1)≠0:=by intro eq;have e:=congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at e;change (n+1)%2^64=0 at e;omega
    have active:v.pc=0x1de0:=by rw [last,f.todo,beq_eq_false_iff_ne.mpr nz];rfl
    have trail:Passage u v slot none:=⟨regs,fun a _=>mem a,⟨fun r _=>regs r,fun a _ _=>mem a,fun q=>mem _⟩⟩
    have g:=f.pass trail
    let a:=ans atCall (Frames.stepRequest 3 l i j start addr x)
    let z:=post v a
    have target:v.getReg .x28≠0:=fun eq=>lane_nonzero slot (g.slotReg.symm.trans eq)
    obtain ⟨hash,zpc,val,frame,watch,next⟩:=round ans atCall l i j start addr x v active target hl hi hj (by omega) g.toValues
    have g' : State z slot l i j (start+1) n mark addr (loNode129 a) := ⟨val,
      (frame.regs _ (by decide)).trans g.slotReg,
      next.trans (by rw [g.todo];exact todo_prev ⟨n,by omega⟩),
      watch.trans (by rw [g.watch];exact clock_prev ⟨mark,hm⟩ ⟨start,by omega⟩)⟩
    obtain ⟨t,kk,cc,tr,bk,bc,stop,v2,f2⟩:=ih (atCall+1) (start+1) (loNode129 a) z (by omega) zpc g'
    have run:=Trace.ordinary (pre.trans test) (hash.trans tr)
    have tr':=Trace.costs run rfl rfl (by omega : 1+n=n+1) (by omega : 1+n=n+1)
    refine ⟨t,_,_,tr',by omega,by omega,stop,?_,?_⟩
    · change Values t l i j (start+(n+1)) addr _
      rw [show start+(n+1)=start+1+n by omega];exact v2
    · exact (((p.effect.trans trail.effect).after frame).trans f2)

end ShrincsGolfCandidate.Sparse2928.SignGuardClimb
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardClimb.run
