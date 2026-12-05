import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignPreparedFields
namespace ShrincsGolfCandidate.Sparse2928.SignPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignDigestCommon SignDecodeDivWord SignSaltMemcpy
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
local instance (a:Word):Decidable (outside a):=by unfold outside;infer_instance
theorem bridge_carry (s : MachineState) (sk : SecretKey) (m : Message) (pc:s.pc=0x27c0)
    (f:SignPrep.Held s) (dat:Words s sk m) (node:s.getMem 0xffdef8=0xffe178) (ra:s.getMem 0xfffde8=0x1010) :
    ∃ k c t, Steps Images.signImage s k c t ∧ k≤400 ∧ c≤400 ∧ SignSalt.Pre t sk m ∧
      t.getReg .x18=0 ∧ SignController.PreparedCarry t ∧ ∀ a,outside a → t.getMem a=s.getMem a := by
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
  have ret:u1.getReg .x1=0x2824:=c1.ra.trans c0.ra
  have msg:u1.getReg .x19=48 := (c1.regs _ (by decide)).trans (c0.regs _ (by decide))
  have dst:u1.getReg .x20=0xffdfb0 := (c1.regs _ (by decide)).trans (c0.regs _ (by decide))
  let m0:=switch.res.toState u1
  have pm:=path_steps (s:=u1) switch trivial (pin_entry (pin_entry (pin_entry (init_entry u1 c1.pc) ret) dst) msg)
  obtain ⟨u2,p2,c2⟩:=copy2 m0 rfl rfl rfl rfl
  obtain ⟨u3,p3,c3⟩:=copy3 u2 c2.pc c2.src c2.dst c2.endPtr
  obtain ⟨u4,p4,c4⟩:=copy4 u3 c3.pc c3.src c3.dst c3.endPtr
  obtain ⟨u5,p5,c5⟩:=copy5 u4 c4.pc c4.src c4.dst c4.endPtr
  have back:u5.getReg .x1=0x2834:=c5.ra.trans (c4.ra.trans (c3.ra.trans c2.ra))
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
    reg .x19 (by decide),reg .x23 (by decide),?_,?_,?_,?_⟩,reg .x18 (by decide),?_,total⟩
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

  · constructor
    · exact (stayed _ (Or.inl (by decide))).trans (show z.getMem 0xffdef8=s.getMem 0xffdef8 from rfl) |>.trans node
    · exact (stayed _ (Or.inl (by decide))).trans (show z.getMem 0xffdef0=0xfff25c from rfl)
    · exact (total _ (by decide +kernel)).trans ra
    · have zz0:z.getMem 0xfff258=0:= rfl
      have zz1:z.getMem 0xfff260=0:=setup_counter1 s
      have zz2:(z.getMem 0xfff268).extractLsb' 0 32=0:=setup_counter2 s
      intro l;fin_cases l
      · change (t.getMem 0xfff258).extractLsb' 32 32=0;rw [stayed _ (Or.inr (by decide)),zz0];rfl
      · change (t.getMem 0xfff260).extractLsb' 0 32=0;rw [stayed _ (Or.inr (by decide)),zz1];rfl
      · change (t.getMem 0xfff260).extractLsb' 32 32=0;rw [stayed _ (Or.inr (by decide)),zz1];rfl
      · change (t.getMem 0xfff268).extractLsb' 0 32=0;rw [stayed _ (Or.inr (by decide)),zz2]

end ShrincsGolfCandidate.Sparse2928.SignPacket
