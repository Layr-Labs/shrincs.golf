import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignPrep
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignSaltMemcpy
namespace ShrincsGolfCandidate.Sparse2928.SignPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignDigestCommon SignDecodeDivWord SignSaltMemcpy
set_option maxRecDepth 17000
set_option maxHeartbeats 750000
def entry := pin (pin (pin (pin SymState.init .x2 SignHmsg.sp) .x9 sigBase) .x18 0) .x19 48
shrincs_block setup := pathRun {} Images.signImage 0x2ee4 40 0x2820 entry
def mid := pin (pin (pin SymState.init .x1 0x2888) .x20 0xffdfb0) .x19 48
shrincs_block switch := pathRun {} Images.signImage 0x2ee4 15 0x2efc mid
shrincs_block finish := pathRun {} Images.signImage 0x289c 2 0x2efc (pin SymState.init .x1 0x289c)
def outside (a : Word) := (a.toNat<0xffdee0 ∨ 0xffdfe0≤a.toNat) ∧ (a.toNat<0xfff258 ∨ 0xfff270≤a.toNat)
local instance (a : Word) : Decidable (outside a) := by unfold outside;infer_instance
structure Words (s : MachineState) (sk : SecretKey) (m : Message) : Prop where
  key : ∀ i : Fin 4,s.getMem (W (8*i.val))=sk.extractLsb' (64*i.val) 64
  msg : ∀ i : Fin 4,s.getMem (W (48+8*i.val))=_root_.Sparse2928.mword m i.val
  data : SignDecodeData.Present s

theorem changed {s t : MachineState} {src dst stop next : Nat} (c : Chunk s t src dst stop next) (a : Word) :
    t.getMem a=if a=BitVec.ofNat 64 dst then s.getMem (BitVec.ofNat 64 src) else s.getMem a := by
  split
  next eq=>subst a;exact c.copied
  next ne=>exact c.frame a ne

theorem bridge (s : MachineState) (sk : SecretKey) (m : Message) (pc:s.pc=0x2820)
    (f:SignPrep.Held s) (dat:Words s sk m) :
    ∃ k c t, Steps Images.signImage s k c t ∧ k≤400 ∧ c≤400 ∧ SignSalt.Pre t sk m ∧
      t.getReg .x18=0 ∧ ∀ a,outside a → t.getMem a=s.getMem a := by
  let z:=setup.res.toState s
  have start:=path_steps (s:=s) setup trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s pc)
    f.sp) f.sig) f.sk) f.msg)
  have zframe (a : Word) (ha:outside a) : z.getMem a=s.getMem a := by
    apply Result.toState_getMem_frame
    intro p hp ep
    have ranges : setup.res.st.mem.all (fun p => p.1.base.isNone &&
        (decide (0xffdee0 ≤ p.1.off.toNat ∧ p.1.off.toNat<0xffdfe0) ||
         decide (0xfff258 ≤ p.1.off.toNat ∧ p.1.off.toNat<0xfff270)))=true := by decide +kernel
    have info:=List.all_eq_true.mp ranges p hp
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at info
    unfold outside at ha;rw [ep] at ha;simp only [Addr.eval,info.1] at ha;rcases info.2 with h|h <;> omega
  obtain ⟨u0,p0,c0⟩:=copy0 z rfl rfl rfl rfl
  obtain ⟨u1,p1,c1⟩:=copy1 u0 c0.pc c0.src c0.dst c0.endPtr
  have ret:u1.getReg .x1=0x2888:=c1.ra.trans c0.ra
  have msg:u1.getReg .x19=48 := (c1.regs _ (by decide)).trans (c0.regs _ (by decide))
  have dst:u1.getReg .x20=0xffdfb0 := (c1.regs _ (by decide)).trans (c0.regs _ (by decide))
  let m0:=switch.res.toState u1
  have pm:=path_steps (s:=u1) switch trivial (pin_entry (pin_entry (pin_entry (init_entry u1 c1.pc) ret) dst) msg)
  obtain ⟨u2,p2,c2⟩:=copy2 m0 rfl rfl rfl rfl
  obtain ⟨u3,p3,c3⟩:=copy3 u2 c2.pc c2.src c2.dst c2.endPtr
  obtain ⟨u4,p4,c4⟩:=copy4 u3 c3.pc c3.src c3.dst c3.endPtr
  obtain ⟨u5,p5,c5⟩:=copy5 u4 c4.pc c4.src c4.dst c4.endPtr
  have back:u5.getReg .x1=0x289c:=c5.ra.trans (c4.ra.trans (c3.ra.trans c2.ra))
  let t:=finish.res.toState u5
  have last:=path_steps (s:=u5) finish trivial (pin_entry (init_entry u5 c5.pc) back)
  have path:=((((((((start.trans p0).trans p1).trans pm).trans p2).trans p3).trans p4).trans p5).trans last)
  have mcopy (a:Word) : m0.getMem a=u1.getMem a := rfl
  have mreg (r:Reg) (hr : keep r) : m0.getReg r=u1.getReg r := by
    cases r <;> first | rfl | exact msg.symm | exact dst.symm | exact False.elim (absurd hr (by decide))
  have reg (r:Reg) (hr:keep r) : t.getReg r=z.getReg r := by
    have fin:t.getReg r=u5.getReg r:=by cases r <;> first | rfl | exact False.elim (absurd hr (by decide))
    exact fin.trans <| (c5.regs r hr).trans <| (c4.regs r hr).trans <| (c3.regs r hr).trans <| (c2.regs r hr).trans <|
      (mreg r hr).trans <| (c1.regs r hr).trans (c0.regs r hr)
  have stayed (a : Word) (ha:a.toNat<0xffdfa0 ∨ 0xffdfd0≤a.toNat) : t.getMem a=z.getMem a := by
    have ne (n : Nat) (range:0xffdfa0≤n ∧ n<0xffdfd0) : a≠W n := by
      intro e;have h:=congrArg BitVec.toNat e;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h;omega
    exact (c5.frame a (ne _ (by decide))).trans <| (c4.frame a (ne _ (by decide))).trans <| (c3.frame a (ne _ (by decide))).trans <|
      (c2.frame a (ne _ (by decide))).trans <| (mcopy a).trans <| (c1.frame a (ne _ (by decide))).trans (c0.frame a (ne _ (by decide)))
  have total (a : Word) (ha:outside a) : t.getMem a=s.getMem a :=
    (stayed a (by unfold outside at ha;omega)).trans (zframe a ha)
  refine ⟨_,_,t,path,by decide +kernel,by decide +kernel,⟨rfl,reg .x2 (by decide),reg .x9 (by decide),
    reg .x19 (by decide),reg .x23 (by decide),?_,?_,?_,?_⟩,reg .x18 (by decide),total⟩
  · change (t.getMem ctrAddr).extractLsb' 0 32=_
    rw [stayed _ (Or.inr (by decide))];rfl
  · intro a ha;exact (total a (by unfold outside;omega)).trans (dat.data a ha)
  · intro i;exact (total _ (by fin_cases i <;> decide +kernel)).trans (dat.msg i)
  · intro i;fin_cases i
    · change u5.getMem 0xffdf98=SignSalt.packet sk m 0
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      rfl
    · change u5.getMem 0xffdfa0=SignSalt.packet sk m 1
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      have val:=dat.key 0
      change s.getMem 0=sk.extractLsb' 0 64 at val
      change s.getMem 0=(sk.extractLsb' 0 128).extractLsb' 0 64
      rw [val];apply BitVec.eq_of_getLsbD_eq;intro j hj;simp [hj,show 0+j<128 by omega]
    · change u5.getMem 0xffdfa8=SignSalt.packet sk m 2
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      have val:=dat.key 1
      change s.getMem 8=sk.extractLsb' 64 64 at val
      change s.getMem 8=(sk.extractLsb' 0 128).extractLsb' 64 64
      rw [val];apply BitVec.eq_of_getLsbD_eq;intro j hj;simp [hj,show 64+j<128 by omega]
    · change u5.getMem 0xffdfb0=SignSalt.packet sk m 3
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact dat.msg 0
    · change u5.getMem 0xffdfb8=SignSalt.packet sk m 4
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact dat.msg 1
    · change u5.getMem 0xffdfc0=SignSalt.packet sk m 5
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact dat.msg 2
    · change u5.getMem 0xffdfc8=SignSalt.packet sk m 6
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      exact dat.msg 3
    · change u5.getMem 0xffdfd0=SignSalt.packet sk m 7
      simp (disch:=decide +kernel) only [changed c5,changed c4,changed c3,changed c2,mcopy,changed c1,changed c0,if_pos,if_neg]
      rfl
end ShrincsGolfCandidate.Sparse2928.SignPacket
#print axioms ShrincsGolfCandidate.Sparse2928.SignPacket.bridge
