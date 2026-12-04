import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireCounterLoop
namespace ShrincsGolfCandidate.Sparse2928.SignWireCounter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon SignWireState
open SignWireBit (W)
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000
def beginPC (p : Fin 5) := W (addr p-12)
structure Header (s : MachineState) (p : Fin 5) : Prop where
  pc : s.pc=beginPC p
  cursor : s.getReg .x10=W (atBit p)
  out : s.getReg .x8=W SignWireBit.origin
  ctr : s.getReg .x18=0xfff258
  sp : s.getReg .x2=stack
def setupState := pin SymState.init .x18 0xfff258
shrincs_block head0 := pathRun {} Images.signImage 0x2cb8 3 0x2cac setupState
shrincs_block head1 := pathRun {} Images.signImage 0x2d08 3 0x2cfc setupState
shrincs_block head2 := pathRun {} Images.signImage 0x2d58 3 0x2d4c setupState
shrincs_block head3 := pathRun {} Images.signImage 0x2da8 3 0x2d9c setupState
shrincs_block head4 := pathRun {} Images.signImage 0x2df8 3 0x2dec setupState

theorem start (s : MachineState) (w : Wire.Signature) (p : Fin 5) (head : Header s p) (raw : Raw s w) :
    ∃ t,Steps Images.signImage s 3 3 t ∧ Cursor t p 0 ∧ t.getReg .x11=(counter w p).zeroExtend 64 ∧
      t.getReg .x18=0xfff258 ∧ t.getReg .x2=stack ∧ t.mem=s.mem := by
  fin_cases p
  · have step:=path_steps head0 (s:=s) trivial (pin_entry (init_entry s head.pc) head.ctr)
    exact ⟨_,step,⟨rfl,head.out,rfl,head.cursor,rfl⟩,
      congrArg (BitVec.zeroExtend 64) (raw.ctrs 0),rfl,head.sp,rfl⟩
  · have step:=path_steps head1 (s:=s) trivial (pin_entry (init_entry s head.pc) head.ctr)
    exact ⟨_,step,⟨rfl,head.out,rfl,head.cursor,rfl⟩,
      congrArg (BitVec.zeroExtend 64) (raw.ctrs 1),rfl,head.sp,rfl⟩
  · have step:=path_steps head2 (s:=s) trivial (pin_entry (init_entry s head.pc) head.ctr)
    exact ⟨_,step,⟨rfl,head.out,rfl,head.cursor,rfl⟩,
      congrArg (BitVec.zeroExtend 64) (raw.ctrs 2),rfl,head.sp,rfl⟩
  · have step:=path_steps head3 (s:=s) trivial (pin_entry (init_entry s head.pc) head.ctr)
    exact ⟨_,step,⟨rfl,head.out,rfl,head.cursor,rfl⟩,
      congrArg (BitVec.zeroExtend 64) (raw.ctrs 3),rfl,head.sp,rfl⟩
  · have step:=path_steps head4 (s:=s) trivial (pin_entry (init_entry s head.pc) head.ctr)
    exact ⟨_,step,⟨rfl,head.out,rfl,head.cursor,rfl⟩,
      congrArg (BitVec.zeroExtend 64) (raw.ctrs 4),rfl,head.sp,rfl⟩

structure NextField (s t : MachineState) (p : Fin 5) : Prop where
  pc : t.pc=pcAt p (width p)
  cursor : t.getReg .x10=W (atBit p + width p)
  out : t.getReg .x8=W SignWireBit.origin
  ctr : t.getReg .x18=0xfff258
  sp : t.getReg .x2=stack
  frame : ∀ a,outside a→t.getMem a=s.getMem a

theorem complete (s : MachineState) (w : Wire.Signature) (p : Fin 5) (head:Header s p) (raw:Raw s w)
    (initial : Stream s w 362 (atBit p)) :
    ∃ t,Steps Images.signImage s (3+width p*17) (3+width p*17) t ∧
      Stream t w 362 (atBit p+width p) ∧ NextField s t p := by
  obtain ⟨v,init,cur,value,ct,sp,mem⟩:=start s w p head raw
  have pre:Stream v w 362 (atBit p):=by change Stored v.mem _ _ _;rw [mem];exact initial
  obtain ⟨t,round,done,acc,fr⟩:=stepsFor v w p (width p) (by omega) cur value pre
  exact ⟨t,init.trans round,acc,done.pc,done.bits,done.out,(fr.regs .x18 (by decide)).trans ct,
    (fr.regs .x2 (by decide)).trans sp,fun a out=>(fr.frame a out).trans (congrFun mem a)⟩

structure End (s t : MachineState) : Prop where
  pc : t.pc=0x2e3c
  sp : t.getReg .x2=stack
  frame : ∀ a,outside a→t.getMem a=s.getMem a

theorem allFields (s : MachineState) (w : Wire.Signature) (head:Header s 0) (raw:Raw s w)
    (initial:Stream s w 362 23306) :
    ∃ t,Steps Images.signImage s 1987 1987 t ∧ Stream t w 362 23422 ∧ End s t := by
  obtain ⟨t0,a0,acc0,f0⟩:=complete s w 0 head raw initial
  have w0:Raw t0 w:=raw.frame f0.frame
  have h1:Header t0 1:=⟨f0.pc,f0.cursor,f0.out,f0.ctr,f0.sp⟩
  obtain ⟨t1,a1,acc1,f1⟩:=complete t0 w 1 h1 w0 acc0
  have w1:Raw t1 w:=w0.frame f1.frame
  have h2:Header t1 2:=⟨f1.pc,f1.cursor,f1.out,f1.ctr,f1.sp⟩
  obtain ⟨t2,a2,acc2,f2⟩:=complete t1 w 2 h2 w1 acc1
  have w2:Raw t2 w:=w1.frame f2.frame
  have h3:Header t2 3:=⟨f2.pc,f2.cursor,f2.out,f2.ctr,f2.sp⟩
  obtain ⟨t3,a3,acc3,f3⟩:=complete t2 w 3 h3 w2 acc2
  have w3:Raw t3 w:=w2.frame f3.frame
  have h4:Header t3 4:=⟨f3.pc,f3.cursor,f3.out,f3.ctr,f3.sp⟩
  obtain ⟨t4,a4,acc4,f4⟩:=complete t3 w 4 h4 w3 acc3
  exact ⟨t4,((((a0.trans a1).trans a2).trans a3).trans a4),acc4,f4.pc,f4.sp,
    fun a h=>(f4.frame a h).trans ((f3.frame a h).trans ((f2.frame a h).trans ((f1.frame a h).trans (f0.frame a h))))⟩
end ShrincsGolfCandidate.Sparse2928.SignWireCounter
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireCounter.allFields
