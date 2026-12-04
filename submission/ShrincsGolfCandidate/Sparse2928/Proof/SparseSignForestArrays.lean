import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestTableZero
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestTableClear
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestWorkClear
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestEnter
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtClear
namespace ShrincsGolfCandidate.Sparse2928.SignForestArrays
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
abbrev W:=BitVec.ofNat 64
def sp:Word:=0xffa9c0
def outside(a:Word):=a.toNat<0xffac98 ∨ 0xffdc98≤a.toNat
def live(r:Reg):Bool:=r∈[Reg.x2,.x20,.x22,.x23]
structure Frame(s t:MachineState):Prop where
  regs(r):live r=true→t.getReg r=s.getReg r
  mem(a:Word):outside a→t.getMem a=s.getMem a
structure Ready(s:MachineState):Prop where
  stack:s.getReg .x2=sp
  sig:s.getReg .x20=0xffe168
  buf:s.getReg .x22=0xffdc98
  reader:s.getReg .x23=0xffdf98

def pinned:=pin (pin (pin (pin (pin SymState.init .x2 0xffdee0) .x10 0xffe0d8) .x12 16) .x13 0xffdf98) .x14 0xffe168
shrincs_block setup:=pathRun {} Images.signImage 0x2f0c 50 0x16b8 pinned
shrincs_block firstEnd:=pathRun {} Images.signImage 0x175c 7 0x2f1c (pin (pin (pin SymState.init .x1 0x1744) .x2 sp) .x8 0xffc498)
shrincs_block secondStart:=pathRun {} Images.signImage 0x2f0c 10 0x1770 (pin SymState.init .x2 sp)
shrincs_block secondEnd:=pathRun {} Images.signImage 0x179c 5 0x2f1c (pin (pin (pin SymState.init .x1 0x178c) .x2 sp) .x8 0xffac98)

theorem start (s:MachineState) (sk:SecretKey) (r:BitVec 128) (f:Nat) (co:DigestGate.Coordinates) (h:SignForestEnter.Entry s sk r f co):
    let t:=setup.res.toState s
    Steps Images.signImage s setup.res.steps setup.res.cycles t ∧ Ready t ∧
    SignHtClear.Byte 0xffc498 6144 t 0 ∧ t.getReg .x1=0x1744 ∧ t.getReg .x8=0xffc498 ∧
    t.getMem 0xffa9d0=0xffe0d8 ∧ t.getMem 0xffaa50=16 ∧ t.getMem 0xffded8=0x29b4 ∧
      ∀a:Word,(a.toNat<0xffa9c0 ∨ 0xffdee0≤a.toNat)→t.getMem a=s.getMem a:=by
  intro t
  have p:=path_steps setup (s:=s) trivial (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.stack) h.output) h.seedAddr) h.readerAddr) h.signature)
  exact ⟨p,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,h.ra,fun a ha=>result_frame_outside_constants setup.res s 0xffa9c0 0xffdee0 a ha (by decide +kernel)⟩

theorem arrays_zero (s:MachineState) (initial:Ready s) (i:SignHtClear.Byte 0xffc498 6144 s 0)
  (ra:s.getReg .x1=0x1744) (ptr:s.getReg .x8=0xffc498):
  ∃t,Steps Images.signImage s 51734 51734 t ∧ t.pc=0x17b0 ∧ Ready t ∧ Frame s t ∧ SignForestTableZero.zeros t 256:=by
  obtain ⟨a,p,f,x⟩:=SignHtClear.loop 0xffc498 6144 (by decide) (by decide) s i 6144 (le_refl _)
  have ar(reg:Reg)(hk:SignHtClear.keep reg):a.getReg reg=s.getReg reg:=f.regs reg hk
  have e:=path_steps firstEnd (s:=a) trivial (pin_entry (pin_entry (pin_entry (init_entry a x.pc) ((ar _ (by unfold SignHtClear.keep;decide)).trans ra)) ((ar _ (by unfold SignHtClear.keep;decide)).trans initial.stack)) ((ar _ (by unfold SignHtClear.keep;decide)).trans ptr))
  let b:=firstEnd.res.toState a
  have be:SignForestTableClear.Row b 0:=⟨rfl,rfl,rfl⟩
  obtain ⟨c,q,g,y,zeros⟩:=SignForestTableZero.run b be 256 (le_refl _)
  have csp:c.getReg .x2=sp:=(g.regs _ rfl).trans (by rfl)
  let d:=secondStart.res.toState c
  have rr:=path_steps secondStart (s:=c) trivial (pin_entry (init_entry c y.pc) csp)
  have de:SignHtClear.Byte 0xffac98 6144 d 0:=⟨rfl,rfl,rfl⟩
  obtain ⟨z,ss,zf,zs⟩:=SignHtClear.loop 0xffac98 6144 (by decide) (by decide) d de 6144 (le_refl _)
  have ez:=path_steps secondEnd (s:=z) trivial (pin_entry (pin_entry (pin_entry (init_entry z zs.pc) (zf.regs _ (by unfold SignHtClear.keep;decide))) (zf.regs _ (by unfold SignHtClear.keep;decide))) (zf.regs _ (by unfold SignHtClear.keep;decide)))
  let v:=secondEnd.res.toState z
  have ve:SignForestWorkClear.Row v 0:=⟨rfl,rfl,rfl⟩
  obtain ⟨t,u,w,last⟩:=SignForestWorkClear.allRows v ve
  have kept(reg:Reg)(hk:live reg=true):t.getReg reg=s.getReg reg:=by
    have h1:SignHtClear.keep reg:=by cases reg <;> first | unfold SignHtClear.keep;decide | cases (show false=true from hk)
    have h2:SignForestWorkClear.unchanged reg=true:=by cases reg <;> first | rfl | cases (show false=true from hk)
    have h3:SignForestTableClear.unchanged reg=true:=by cases reg <;> first | rfl | cases (show false=true from hk)
    apply (w.regs _ h2).trans
    cases reg <;> first | cases (show false=true from hk) | exact ((zf.regs _ h1).trans ((g.regs _ h3).trans (f.regs _ h1))) | exact initial.stack.symm
  have trace:=(((((p.trans e).trans q).trans rr).trans ss).trans ez).trans u
  refine ⟨t,trace,last.pc,
    ⟨(kept _ rfl).trans initial.stack,(kept _ rfl).trans initial.sig,(kept _ rfl).trans initial.buf,(kept _ rfl).trans initial.reader⟩,⟨kept,?_⟩,?_⟩
  · intro adr ha;unfold outside at ha
    have left:adr.toNat<0xffac98 ∨ 0xffac98+6144≤adr.toNat:=by omega
    have right:adr.toNat<0xffc498 ∨ 0xffc498+6144≤adr.toNat:=by omega
    exact (w.mem adr left).trans ((zf.mem adr left).trans ((g.mem adr right).trans (f.mem adr right)))
  · intro j hj k
    have safe:∀(j:Fin 256)(k:Fin 3),0xffac98+6144≤(SignCrownPair.lane j.val k.val).toNat:=by decide +kernel
    exact (w.mem _ (Or.inr (safe j k))).trans ((zf.mem _ (Or.inr (safe j k))).trans (zeros j hj k))

theorem arrays (s:MachineState) (initial:Ready s) (i:SignHtClear.Byte 0xffc498 6144 s 0)
  (ra:s.getReg .x1=0x1744) (ptr:s.getReg .x8=0xffc498):
  ∃t,Steps Images.signImage s 51734 51734 t ∧ t.pc=0x17b0 ∧ Ready t ∧ Frame s t:=by
  obtain ⟨t,p,pc,base,frame,_⟩:=arrays_zero s initial i ra ptr
  exact ⟨t,p,pc,base,frame⟩
end ShrincsGolfCandidate.Sparse2928.SignForestArrays
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestArrays.arrays
