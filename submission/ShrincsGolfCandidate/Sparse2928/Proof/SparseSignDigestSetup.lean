import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestMemcpy
namespace ShrincsGolfCandidate.Sparse2928.SignDigestSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignHmsg SignDigestCommon SignDigestMemcpy
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
shrincs_block setup := pathRun {} Images.signImage 0x2e4c 40 0x2868 base
def mid := pin (pin (pin SymState.init .x1 0x28b4) .x21 0xffdf30) .x19 48
shrincs_block switch := pathRun {} Images.signImage 0x2e4c 15 0x2e64 mid
shrincs_block finish := pathRun {} Images.signImage 0x28c4 2 0x2e64 (pin SymState.init .x1 0x28c4)
def head (old n : Word) : Word :=
  let h:=replaceWord32 old 0 3
  replaceByte (replaceByte (replaceByte (replaceByte h 4 (n.truncate 8))
    5 ((n>>>8).truncate 8)) 6 ((n>>>16).truncate 8)) 7 ((n>>>24).truncate 8)
theorem head_word (old n : Word) : head old n=(n.extractLsb' 0 32) ++ (3#32) := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  rw [BitVec.getLsbD_append]
  interval_cases i <;> simp [head,replaceByte,replaceWord32,BitVec.truncate,BitVec.zeroExtend]
theorem header (s : MachineState) (n : Nat) (word:s.getReg .x11=BitVec.ofNat 64 n) (hn:n<2^25) :
    (setup.res.toState s).getMem 0xffdf18=BitVec.ofNat 64 (3+2^32*(n%2^25)) := by
  change head (s.getMem 0xffdf18) (s.getReg .x11)=_
  rw [head_word,word]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (show (3#32).toNat<2^32 by decide)]
  simp only [Nat.shiftLeft_eq,BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_zero]
  omega

theorem copyFrame {s t source dest stop next} (c:Chunk s t source dest stop next)
    (region:0xffdf18≤dest ∧ dest<0xffdf58) : Frame s t := by
  refine ⟨c.regs,?_⟩
  intro a ha
  apply c.frame
  intro eq
  have en:=congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at en;omega

theorem trans {s t u : MachineState} (a:Frame s t) (b:Frame t u) : Frame s u :=
  ⟨fun r h=>(b.regs r h).trans (a.regs r h),fun i h=>(b.mem i h).trans (a.mem i h)⟩

theorem changed {s t : MachineState} {src dst stop next : Nat} (c : Chunk s t src dst stop next) (a : Word) :
    t.getMem a=if a=BitVec.ofNat 64 dst then s.getMem (BitVec.ofNat 64 src) else s.getMem a := by
  split
  next eq=>subst a;exact c.copied
  next ne=>exact c.frame a ne

theorem run (s : MachineState) (m : Message) (salt : BitVec 128) (n : Nat) (pc:s.pc=0x2868)
    (f:Registers s) (data:Sources s m salt) (count:s.getReg .x11=BitVec.ofNat 64 n) (cap:n<2^25) :
    ∃ k c t, Steps Images.signImage s k c t ∧ k≤370 ∧ c≤370 ∧ t.pc=0x28c4 ∧
      (∀ i : Fin 8,t.getMem (BitVec.ofNat 64 (src+8*i.val))=inputWords m salt n i) ∧ Frame s t := by
  let z:=setup.res.toState s
  have start:=path_steps (s:=s) setup trivial (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry
    (pin_entry (init_entry s pc) f.stack) f.tag) f.sig) f.msg) f.dest1) f.dest2)
  have zf:Frame s z := by
    refine ⟨?_,?_⟩
    · intro r hr;cases r <;> first | exact f.stack.symm | exact f.tag.symm | exact f.sig.symm | exact f.msg.symm | exact f.dest1.symm | exact f.dest2.symm | rfl | exact False.elim (absurd hr (by decide))
    · intro a ha;exact result_frame_outside_constants setup.res s 0xffdf18 0xffdf58 a ha (by decide +kernel)
  obtain ⟨u0,p0,c0⟩:=copy0 z rfl rfl rfl rfl
  obtain ⟨u1,p1,c1⟩:=copy1 u0 c0.pc c0.src c0.dst c0.endPtr
  have ret:u1.getReg .x1=0x28b4:=c1.ra.trans c0.ra
  have msg:u1.getReg .x19=48 := (c1.regs _ (by decide)).trans (c0.regs _ (by decide))
  have dst:u1.getReg .x21=0xffdf30 := (c1.regs _ (by decide)).trans (c0.regs _ (by decide))
  let m0:=switch.res.toState u1
  have pm:=path_steps (s:=u1) switch trivial (pin_entry (pin_entry (pin_entry (init_entry u1 c1.pc) ret) dst) msg)
  have midFrame : Frame u1 m0 := by
    refine ⟨?_,fun _ _=>rfl⟩
    intro r hr;cases r <;> first | exact dst.symm | exact msg.symm | rfl | exact False.elim (absurd hr (by decide))
  obtain ⟨u2,p2,c2⟩:=copy2 m0 rfl rfl rfl rfl
  obtain ⟨u3,p3,c3⟩:=copy3 u2 c2.pc c2.src c2.dst c2.endPtr
  obtain ⟨u4,p4,c4⟩:=copy4 u3 c3.pc c3.src c3.dst c3.endPtr
  obtain ⟨u5,p5,c5⟩:=copy5 u4 c4.pc c4.src c4.dst c4.endPtr
  have back:u5.getReg .x1=0x28c4:=c5.ra.trans (c4.ra.trans (c3.ra.trans c2.ra))
  let t:=finish.res.toState u5
  have last:=path_steps (s:=u5) finish trivial (pin_entry (init_entry u5 c5.pc) back)
  have path:=((((((((start.trans p0).trans p1).trans pm).trans p2).trans p3).trans p4).trans p5).trans last)
  refine ⟨_,_,t,path,by decide +kernel,by decide +kernel,rfl,?_,?_⟩
  · intro i
    have mcopy (a:Word) : m0.getMem a=u1.getMem a := rfl
    fin_cases i
    · change u5.getMem 0xffdf18=inputWords m salt n 0
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact header s n count cap
    · change u5.getMem 0xffdf20=inputWords m salt n 1
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact data.salt0
    · change u5.getMem 0xffdf28=inputWords m salt n 2
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact data.salt1
    · change u5.getMem 0xffdf30=inputWords m salt n 3
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact data.msg 0
    · change u5.getMem 0xffdf38=inputWords m salt n 4
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact data.msg 1
    · change u5.getMem 0xffdf40=inputWords m salt n 5
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact data.msg 2
    · change u5.getMem 0xffdf48=inputWords m salt n 6
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact data.msg 3
    · change u5.getMem 0xffdf50=inputWords m salt n 7
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact rfl
  · have cf:=trans (trans (trans (trans (trans (trans (trans zf (copyFrame c0 (by decide))) (copyFrame c1 (by decide)))
        midFrame) (copyFrame c2 (by decide))) (copyFrame c3 (by decide))) (copyFrame c4 (by decide))) (copyFrame c5 (by decide))
    exact ⟨fun r hr => (show t.getReg r=u5.getReg r by cases r <;> first | rfl | exact False.elim (absurd hr (by decide))).trans (cf.regs r hr),cf.mem⟩
end ShrincsGolfCandidate.Sparse2928.SignDigestSetup
#print axioms ShrincsGolfCandidate.Sparse2928.SignDigestSetup.run
