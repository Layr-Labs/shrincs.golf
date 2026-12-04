import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenChain
namespace ShrincsGolfCandidate.Sparse2928.KeygenLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests KeygenChain
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

shrincs_block test := symRunAux {} (Images.keygenCode.drop 262) 0x1418 1 SymState.init

def base (leaf digit step : Nat) : Word :=
  BitVec.ofNat 64 (3*4096+65536*leaf+2^28*digit+2^33*step)

theorem advance (leaf digit step : Nat) : base leaf digit step+0x200000000=base leaf digit (step+1) := by
  unfold base
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 8589934592=_
  rw [←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc,show (2:Nat)^33=8589934592 by decide]

theorem tagged (leaf digit step : Nat) (l : leaf<256) (j : digit<20) (k : step<70) (b : BitVec 1) :
    base leaf digit step+(topBit64 b <<< 40)=Frames.header (Frames.base 0 0 3 leaf digit step) (topBit64 b) := by
  apply BitVec.eq_of_toNat_eq
  rw [Frames.header,BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (Frames.base 0 0 3 leaf digit step).isLt]
  simp only [base,topBit64,Frames.base,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.shiftLeft_eq]
  have bit:=b.isLt
  change b.toNat<2 at bit
  omega

structure State (s : MachineState) (leaf digit step n : Nat) (x : Node129) : Prop where
  pc : s.pc=0x1418
  stack : s.getReg .x2=sp
  buf : s.getReg .x24=BitVec.ofNat 64 src
  save : s.getReg .x15=0
  increment : s.getReg .x8=1
  header : s.getReg .x18=base leaf digit step
  count : s.getReg .x16=BitVec.ofNat 64 n
  low : s.getReg .x10=x.1
  high : s.getReg .x11=x.2.1
  bit : s.getReg .x12=topBit64 x.2.2
  address : s.getMem 0xfffcf0=0
  z4 : s.getMem 0xfffd08=0
  z5 : s.getMem 0xfffd10=0
  z6 : s.getMem 0xfffd18=0
  z7 : s.getMem 0xfffd20=0

theorem gate (s : MachineState) (pc : s.pc=0x1418) :
    Steps Images.keygenImage s test.res.steps test.res.cycles (test.res.toState s) :=
  block_steps test (codeAt_drop Images.keygenImage 0x1418 262 rfl (by decide)) trivial (init_entry s pc)

theorem gate_pc (s : MachineState) : (test.res.toState s).pc=if s.getReg .x16==0 then 0x12bc else 0x141c := rfl

theorem decrement (n : Fin 70) : BinOp.eval (.w .add) (BitVec.ofNat 64 (n.val+1)) 0xffffffffffffffff=
    BitVec.ofNat 64 n.val := by revert n;decide +kernel

def chainOn (answer : Tape) (i leaf digit step : Nat) (x : Node129) : Nat → Node129
  | 0 => x
  | n+1 =>
    let a:=answer i (Frames.stepRequest 0 3 leaf digit step 0 x)
    chainOn answer (i+1) leaf digit (step+1) (loNode129 a) n

theorem roundConcrete (answer : Tape) (i leaf digit step n : Nat) (x : Node129) (s : MachineState)
    (l : leaf<256) (j : digit<20) (endBound : step+(n+1)≤70) (h : State s leaf digit step (n+1) x) :
    let a:=answer i (Frames.stepRequest 0 3 leaf digit step 0 x)
    let t:=stateAfter (test.res.toState s) a
    ∃ k c,Trace Images.keygenImage answer i s k c 1 1 t ∧ k≤27 ∧ c≤176 ∧
      State t leaf digit (step+1) n (loNode129 a) := by
  intro a t
  let v:=test.res.toState s
  have nz : (s.getReg .x16==0)=false := by
    rw [h.count,beq_eq_false_iff_ne]
    intro z
    have zz:=congrArg BitVec.toNat z
    simp only [BitVec.toNat_ofNat] at zz
    change (n+1)%2^64=0 at zz
    omega
  have active : v.pc=0x141c := by rw [gate_pc,nz];rfl
  have input : Input v leaf digit step x :=
    ⟨active,h.stack,h.buf,h.save,h.increment,by
      change s.getReg .x18+(s.getReg .x12 <<< 40)=_
      rw [h.header,h.bit,tagged leaf digit step l j (by omega)],
      h.low,h.high,h.address,h.z4,h.z5,h.z6,h.z7⟩
  obtain ⟨k,c,tr,hk,hc,p,lo,hi,top,head⟩ := concrete answer i v leaf digit step x input
  refine ⟨_,_,Trace.ordinary (gate s h.pc) tr,?_,?_,?_⟩
  · change k+1≤27;omega
  · change 1+c≤176;omega
  refine ⟨p,rfl,rfl,rfl,rfl,head.trans ?_,?_,lo,hi,top,?_,?_,?_,?_,?_⟩
  · change s.getReg .x18+0x200000000=_
    rw [h.header,advance]
  · change BinOp.eval (.w .add) (s.getReg .x16) 0xffffffffffffffff=_
    rw [h.count];exact decrement ⟨n,by omega⟩
  · exact h.address
  · exact h.z4
  · exact h.z5
  · exact h.z6
  · exact h.z7

theorem round (answer : Tape) (i leaf digit step n : Nat) (x : Node129) (s : MachineState)
    (l : leaf<256) (j : digit<20) (endBound : step+(n+1)≤70) (h : State s leaf digit step (n+1) x) :
    let a:=answer i (Frames.stepRequest 0 3 leaf digit step 0 x)
    ∃ k c t,Trace Images.keygenImage answer i s k c 1 1 t ∧ k≤27 ∧ c≤176 ∧
      State t leaf digit (step+1) n (loNode129 a) := by
  intro a
  obtain ⟨k,c,run,kh,ch,next⟩:=roundConcrete answer i leaf digit step n x s l j endBound h
  exact ⟨k,c,_,run,kh,ch,next⟩

theorem run (answer : Tape) (i leaf digit step n : Nat) (x : Node129) (s : MachineState)
    (l : leaf<256) (j : digit<20) (endBound : step+n≤70) (h : State s leaf digit step n x) :
    ∃ k c t, Trace Images.keygenImage answer i s k c n n t ∧
      k≤27*n+1 ∧ c≤176*n+1 ∧ t.pc=0x12bc ∧
      t.getReg .x10=(chainOn answer i leaf digit step x n).1 ∧
      t.getReg .x11=(chainOn answer i leaf digit step x n).2.1 ∧
      t.getReg .x12=topBit64 (chainOn answer i leaf digit step x n).2.2 := by
  induction n generalizing i step x s with
  | zero =>
    refine ⟨_,_,_,Trace.ofSteps (gate s h.pc),by decide,by decide,?_,h.low,h.high,h.bit⟩
    rw [gate_pc,h.count];rfl
  | succ n ih =>
    obtain ⟨k,c,t,tr,hk,hc,right⟩:=round answer i leaf digit step n x s l j endBound h
    obtain ⟨k',c',z,tr',hk',hc',last,lo,hi,top⟩:=ih (i+1) (step+1) _ t (by omega) right
    have joined:=tr.trans tr'
    have out:=Trace.costs joined rfl rfl (show 1+n=n+1 by omega) (show 1+n=n+1 by omega)
    exact ⟨_,_,z,out,by omega,by omega,last,lo,hi,top⟩

end ShrincsGolfCandidate.Sparse2928.KeygenLoop
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLoop.run
