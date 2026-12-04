import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignPreparedStart
namespace ShrincsGolfCandidate.Sparse2928.SignPrep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignDigestCommon SignDecodeDivWord SignSaltMemcpy
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
theorem front_ptr (s : MachineState) (h:In s) :
    ∃ t, Steps Images.signImage s begin.res.steps begin.res.cycles t ∧ SignClear.Byte t 0 ∧
      t.getReg .x1=0x27fc ∧ Held t ∧ t.getMem 0xffdef8=0xffe178 ∧ Frame s t := by
  have path:=path_steps (s:=s) begin trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s h.pc)
    h.sp) h.sig) h.sk) h.msg)
  refine ⟨_,path,⟨rfl,rfl,rfl⟩,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,⟨?_,?_⟩⟩
  · intro a ha;exact result_frame_outside_constants begin.res s 0xffdee0 0xffe160 a ha.1 (by decide +kernel)
  · intro i;fin_cases i <;> rfl

theorem clear_ptr (s : MachineState) (h:In s) :
    ∃ k c t, Steps Images.signImage s k c t ∧ k≤18220 ∧ c≤18220 ∧ t.pc=0x2820 ∧ Held t ∧ t.getMem 0xffdef8=0xffe178 ∧ Frame s t := by
  obtain ⟨u,start,bs,ret,f,ptr,bf⟩:=front_ptr s h
  obtain ⟨v,bytes,b,vByte⟩:=SignClear.allBytes u bs
  obtain ⟨w,middle,rs,fw,wm⟩:=mid v (keep_held f b) vByte.pc ((b.regs .x1 (by decide)).trans ret)
  obtain ⟨t,finish,z,r⟩:=SignClear.allRows w rs
  have e (a : Word) (valid:SignClear.outside a) : t.getMem a=u.getMem a :=
    (z.mem a valid).trans ((congrFun wm _).trans (b.mem a valid))
  exact ⟨_,_,t,((start.trans bytes).trans middle).trans finish,by decide +kernel,by decide +kernel,r.pc,keep_held fw z,(e _ (by exact Or.inl (by decide))).trans ptr,
    ⟨fun a ha=>(e a ha.2).trans (bf.mem a ha),fun i=>(e (address i) (by
      fin_cases i <;> exact Or.inl (by decide +kernel))).trans (bf.saves i)⟩⟩

end ShrincsGolfCandidate.Sparse2928.SignPrep
