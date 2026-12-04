import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireCounterRun
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireNodes
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireCounters
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWireCounterCode VerifyWireCounterRun VerifyWireFields VerifyWireStep
set_option maxHeartbeats 700000
set_option maxRecDepth 14000

def exitState := pin (pin (pin SymState.init .x18 0xfffda8) .x2 0xffecb0) .x8 48
shrincs_block finalCall := pathRun {} Images.verifyImage 0x2000 6 0x266c exitState

def counter (p : Wire.Decoded) : Fin 5→BitVec 32 := ![p.forest.setWidth 32,p.ht0.setWidth 32,p.ht1.setWidth 32,p.ht2.setWidth 32,p.ht3.setWidth 32]

structure Ready (s t : MachineState) (w : Wire.Signature) : Prop where
  pc : t.pc=0x2000
  sp : t.getReg .x2=0xffecb0
  pk : t.getReg .x11=32
  msg : t.getReg .x12=48
  sig : t.getReg .x13=0xffecb8
  ra : t.getReg .x1=0x267c
  counters (j : Fin 5) : tail t j=counter (Wire.rawView w) j
  frame (a : Word) (outside : touched a) : t.getMem a=s.getMem a

private theorem final_store (s : MachineState) (j : Fin 5) :
    tail (finalCall.res.toState s) j=changeLane s (some (4,.x13)) j := by
  fin_cases j <;> first | rfl | exact VerifyDecodeReadback.word_halves (s.getMem 0xfffdb8) ((s.getReg .x13).truncate 32) 0 0

private theorem narrow {n : Nat} (v : BitVec n) : (v.setWidth 64).truncate 32=v.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi;simp [BitVec.truncate,BitVec.getLsbD_setWidth,hi,show i<64 by omega]

theorem run (s : MachineState) (w : Wire.Signature) (lp : Loop s 180) (pub : PublicWords s w) :
    ∃ k c t,Steps Images.verifyImage s k c t ∧ k≤1340 ∧ c≤1340 ∧ Ready s t w := by
  obtain ⟨s1,r1,a1⟩:=f_run s w pub lp.pc lp.sig lp.cursor lp.outCtr
  obtain ⟨s2,r2,a2⟩:=h0_run s1 w (public_words w pub a1.frame) a1.pc a1.frame.fixed a1.cursor a1.frame.ctr
  have p2:=public_words w (public_words w pub a1.frame) a2.frame
  obtain ⟨s3,r3,a3⟩:=h1_run s2 w p2 a2.pc a2.frame.fixed a2.cursor a2.frame.ctr
  obtain ⟨s4,r4,a4⟩:=h2_run s3 w (public_words w p2 a3.frame) a3.pc a3.frame.fixed a3.cursor a3.frame.ctr
  obtain ⟨s5,r5,a5⟩:=h3_run s4 w (public_words w (public_words w p2 a3.frame) a4.frame) a4.pc a4.frame.fixed a4.cursor a4.frame.ctr
  have sp := a5.frame.sp.trans (a4.frame.sp.trans (a3.frame.sp.trans (a2.frame.sp.trans (a1.frame.sp.trans lp.sp))))
  have msg:= a5.frame.msg.trans (a4.frame.msg.trans (a3.frame.msg.trans (a2.frame.msg.trans (a1.frame.msg.trans lp.msg))))
  have pk:= a5.frame.pk.trans (a4.frame.pk.trans (a3.frame.pk.trans (a2.frame.pk.trans (a1.frame.pk.trans lp.pk))))
  have rc:=path_steps finalCall (s:=s5) trivial (pin_entry (pin_entry (pin_entry (init_entry s5 a5.pc) a5.frame.ctr) sp) msg)
  refine ⟨_,_,_,(((((r1.trans r2).trans r3).trans r4).trans r5).trans rc),by decide +kernel,by decide +kernel,
    rfl,rfl,pk,rfl,rfl,rfl,?_,?_⟩
  · intro j;fin_cases j
    all_goals simp (disch:=decide +kernel) only [final_store,a5.stored,a4.stored,a3.stored,a2.stored,a1.stored,
      changeLane,if_pos,if_neg,a1.value,a2.value,a3.value,a4.value,a5.value,narrow]
    · exact congrArg (BitVec.setWidth 32) (Wire.raw_forest w).symm
    · exact congrArg (BitVec.setWidth 32) (Wire.raw_ht0 w).symm
    · exact congrArg (BitVec.setWidth 32) (Wire.raw_ht1 w).symm
    · exact congrArg (BitVec.setWidth 32) (Wire.raw_ht2 w).symm
    · exact congrArg (BitVec.setWidth 32) (Wire.raw_ht3 w).symm
  · intro a h
    exact (result_frame_outside_constants finalCall.res s5 0xfffda8 0xfffdc0 a h (by decide +kernel)).trans <|
      (a5.frame.ram a h).trans <| (a4.frame.ram a h).trans <| (a3.frame.ram a h).trans <|
      (a2.frame.ram a h).trans <| a1.frame.ram a h

end ShrincsGolfCandidate.Sparse2928.VerifyWireCounters
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWireCounters.run
