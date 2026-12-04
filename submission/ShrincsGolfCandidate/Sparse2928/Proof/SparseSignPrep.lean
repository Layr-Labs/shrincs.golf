import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignClear
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignSaltSearch
namespace ShrincsGolfCandidate.Sparse2928.SignPrep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon SignDigestCommon SignDecodeDivWord
set_option maxRecDepth 19000
set_option maxHeartbeats 750000
def initial := pin (pin (pin (pin SymState.init .x2 0xffe160) .x10 sigBase) .x12 0) .x13 48
shrincs_block begin := pathRun {} Images.signImage 0x2f0c 32 0x279c initial
shrincs_block rows := pathRun {} Images.signImage 0x280c 8 0x2f1c (pin (pin SymState.init .x1 0x27fc) .x9 sigBase)
def saved (i : Fin 13) : Reg := ![.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] i
def address (i : Fin 13) := W (0xffe158-8*i.val)
def beyond (a : Word) := (a.toNat<0xffdee0 ∨ 0xffe160≤a.toNat) ∧ SignClear.outside a
local instance (a : Word) : Decidable (beyond a) := by unfold beyond SignClear.outside;infer_instance

structure In (s : MachineState) : Prop where
  pc : s.pc=0x279c
  sp : s.getReg .x2=0xffe160
  sig : s.getReg .x10=sigBase
  sk : s.getReg .x12=0
  msg : s.getReg .x13=48
structure Held (s : MachineState) : Prop where
  sp : s.getReg .x2=SignHmsg.sp
  sig : s.getReg .x9=sigBase
  sk : s.getReg .x18=0
  msg : s.getReg .x19=48
structure Frame (s t : MachineState) : Prop where
  mem : ∀ a, beyond a → t.getMem a=s.getMem a
  saves : ∀ i : Fin 13, t.getMem (address i)=s.getReg (saved i)

theorem keep_held {s t} (h:Held s) (f:SignClear.Frame s t) : Held t :=
  ⟨(f.regs .x2 (by decide)).trans h.sp,(f.regs .x9 (by decide)).trans h.sig,
   (f.regs .x18 (by decide)).trans h.sk,(f.regs .x19 (by decide)).trans h.msg⟩

theorem front (s : MachineState) (h:In s) :
    ∃ t, Steps Images.signImage s begin.res.steps begin.res.cycles t ∧ SignClear.Byte t 0 ∧
      t.getReg .x1=0x27fc ∧ Held t ∧ Frame s t := by
  have path:=path_steps (s:=s) begin trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s h.pc)
    h.sp) h.sig) h.sk) h.msg)
  refine ⟨_,path,⟨rfl,rfl,rfl⟩,rfl,⟨rfl,rfl,rfl,rfl⟩,⟨?_,?_⟩⟩
  · intro a ha;exact result_frame_outside_constants begin.res s 0xffdee0 0xffe160 a ha.1 (by decide +kernel)
  · intro i;fin_cases i <;> rfl

theorem mid (s : MachineState) (f:Held s) (pc:s.pc=0x2f1c) (ret:s.getReg .x1=0x27fc) :
    ∃ t, Steps Images.signImage s rows.res.steps rows.res.cycles t ∧ SignClear.Row t 0 ∧ Held t ∧ t.mem=s.mem :=
  ⟨_,path_steps (s:=s) rows trivial (pin_entry (pin_entry (init_entry s pc) ret) f.sig),⟨rfl,rfl,rfl⟩,
    ⟨f.sp,rfl,f.sk,f.msg⟩,rfl⟩

theorem clear (s : MachineState) (h:In s) :
    ∃ k c t, Steps Images.signImage s k c t ∧ k≤18220 ∧ c≤18220 ∧ t.pc=0x2820 ∧ Held t ∧ Frame s t := by
  obtain ⟨u,start,bs,ret,f,bf⟩:=front s h
  obtain ⟨v,bytes,b,vByte⟩:=SignClear.allBytes u bs
  obtain ⟨w,middle,rs,fw,wm⟩:=mid v (keep_held f b) vByte.pc ((b.regs .x1 (by decide)).trans ret)
  obtain ⟨t,finish,z,r⟩:=SignClear.allRows w rs
  have e (a : Word) (valid:SignClear.outside a) : t.getMem a=u.getMem a :=
    (z.mem a valid).trans ((congrFun wm _).trans (b.mem a valid))
  exact ⟨_,_,t,((start.trans bytes).trans middle).trans finish,by decide +kernel,by decide +kernel,r.pc,keep_held fw z,
    ⟨fun a ha=>(e a ha.2).trans (bf.mem a ha),fun i=>(e (address i) (by
      fin_cases i <;> exact Or.inl (by decide +kernel))).trans (bf.saves i)⟩⟩
end ShrincsGolfCandidate.Sparse2928.SignPrep
#print axioms ShrincsGolfCandidate.Sparse2928.SignPrep.clear
