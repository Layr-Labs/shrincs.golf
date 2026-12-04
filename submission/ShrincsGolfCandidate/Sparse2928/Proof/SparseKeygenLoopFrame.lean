import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLoop
namespace ShrincsGolfCandidate.Sparse2928.KeygenLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests KeygenChain
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

theorem chainOn_const (h : Hash) (i leaf digit step : Nat) (x : Node129) (n : Nat) :
    chainOn (fun _ => h) i leaf digit step x n=Frames.walk h 0 3 leaf digit 0 step x n := by
  induction n generalizing i step x with
  | zero => rfl
  | succ n ih => exact ih (i+1) (step+1) _

def keeps : Reg→Bool
  | .x5 | .x10 | .x11 | .x12 | .x13 | .x16 | .x17 | .x18 => false
  | _ => true

structure Frame (s t : MachineState) : Prop where
  regs : ∀ r, keeps r=true → t.getReg r=s.getReg r
  mem : ∀ a : Word,(a.toNat<0xfffce8 ∨ 0xfffd08≤a.toNat) →
    (a.toNat<0xfffea8 ∨ 0xfffec8≤a.toNat) → t.getMem a=s.getMem a

theorem Frame.trans {s t u : MachineState} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨fun r hr => (b.regs r hr).trans (a.regs r hr),fun x h₁ h₂ => (b.mem x h₁ h₂).trans (a.mem x h₁ h₂)⟩

theorem frame_one (s : MachineState) (a : BitVec 256) (leaf digit step n : Nat) (x : Node129)
    (h : State s leaf digit step n x) : Frame s (stateAfter (test.res.toState s) a) := by
  let u:=call.res.toState (test.res.toState s)
  constructor
  · intro r hr
    cases r
    case x2 => exact h.stack.symm
    case x8 => exact h.increment.symm
    case x15 => exact h.save.symm
    case x24 => exact h.buf.symm
    all_goals first | cases (show false=true from hr) | rfl
  · intro addr hsrc hdst
    change (writeHash u a).getMem addr=_
    rw [writeHash_frame u a addr (BitVec.ofNat 64 dst) rfl]
    · exact result_frame_outside_constants call.res (test.res.toState s) 0xfffce8 0xfffd08 addr hsrc (by decide +kernel)
    · have n (x : Nat) (h : 0xfffea8≤x ∧ x<0xfffec8) : addr≠BitVec.ofNat 64 x := by
        intro e
        have eq:=congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
        omega
      exact ⟨n 0xfffec0 (by decide),n 0xfffeb8 (by decide),n 0xfffeb0 (by decide),n 0xfffea8 (by decide)⟩

theorem full (answer : Tape) (i leaf digit step n : Nat) (x : Node129) (s : MachineState)
    (l : leaf<256) (j : digit<20) (endBound : step+n≤70) (h : State s leaf digit step n x) :
    ∃ k c t,Trace Images.keygenImage answer i s k c n n t ∧
      k≤27*n+1 ∧ c≤176*n+1 ∧ Frame s t ∧ t.pc=0x12bc ∧
      t.getReg .x10=(chainOn answer i leaf digit step x n).1 ∧
      t.getReg .x11=(chainOn answer i leaf digit step x n).2.1 ∧
      t.getReg .x12=topBit64 (chainOn answer i leaf digit step x n).2.2 := by
  induction n generalizing i step x s with
  | zero =>
    refine ⟨_,_,_,Trace.ofSteps (gate s h.pc),by decide,by decide,⟨?_,fun _ _ _=>rfl⟩,?_,h.low,h.high,h.bit⟩
    · intro r _;cases r <;> rfl
    · rw [gate_pc,h.count];rfl
  | succ n ih =>
    let d:=answer i (Frames.stepRequest 0 3 leaf digit step 0 x)
    let t:=stateAfter (test.res.toState s) d
    obtain ⟨k,c,tr,hk,hc,next⟩:=roundConcrete answer i leaf digit step n x s l j endBound h
    have f:=frame_one s d leaf digit step (n+1) x h
    obtain ⟨k',c',u,tr',hk',hc',fr,pc,lo,hi,top⟩:=ih (i+1) (step+1) _ t (by omega) next
    have phys:=(tr.trans tr').costs rfl rfl (show 1+n=n+1 by omega) (show 1+n=n+1 by omega)
    exact ⟨_,_,u,phys,by omega,by omega,f.trans fr,pc,lo,hi,top⟩

end ShrincsGolfCandidate.Sparse2928.KeygenLoop
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLoop.frame_one
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLoop.full
