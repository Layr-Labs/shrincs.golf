import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperParentHash
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open VerifyUpperBlocks VerifyWotsDigitStep
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

def chosen (s:MachineState) (o:Bool) := (reorder o).toState (select.res.toState s)
def atHash (s:MachineState) (o:Bool) := issue.res.toState (chosen s o)
def result (s:MachineState) (o:Bool) (a:BitVec 256) := resume.res.toState (writeHash (atHash s o) a)
def kept (r:Reg) : Bool := r∉[Reg.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x17,.x18,.x28,.x29]

structure Control (s:MachineState) (l j:Nat) (ix:Fin 1024) (pos:Fin 180) (tree:Word) : Prop where
  pc:s.pc=0x1f90
  spReg:s.getReg .x2=sp
  ptr:s.getReg .x13=VerifyWirePayload.slot pos+16
  idx:s.getReg .x18=W ix.val
  lowHead:s.getReg .x14=iter l j
  addr:s.getReg .x9=tree
  stride:s.getReg .x16=0x10000000

structure Effect (s t:MachineState) (l j:Nat) (ix:Fin 1024) (pos:Fin 180) (a:BitVec 256) : Prop where
  pc:t.pc=if VerifyWirePayload.slot pos+16+24=s.getReg .x15 then 0x1fc0 else 0x1f90
  ptr:t.getReg .x13=VerifyWirePayload.slot pos+16+24
  header:t.getReg .x14=iter l (j+1)
  ixReg:t.getReg .x18=W (ix.val/2)
  lo:t.getReg .x11=a.extractLsb' 0 64
  hi:t.getReg .x10=a.extractLsb' 64 64
  top:t.getReg .x12=0
  regs:∀ r,kept r=true → t.getReg r=s.getReg r
  mem:∀ ad:Word,(ad.toNat<0xffe838 ∨ 0xffe898≤ad.toNat) → t.getMem ad=s.getMem ad

theorem effect (s:MachineState) (o:Bool) (a:BitVec 256) (l j:Nat) (ix:Fin 1024) (pos:Fin 180) (tree:Word)
   (h:Control s l j ix pos tree) :
    Effect s (result s o a) l j ix pos a := by
  let v:=chosen s o
  let z:=atHash s o
  let w:=writeHash z a
  let t:=result s o a
  have wr : (atHash s o).getReg .x12=0xffe838:=rfl
  have lo : w.getMem 0xffe838=a.extractLsb' 0 64 := (writeHash_words z a 0xffe838 wr _).trans (by rfl)
  have hi : w.getMem 0xffe840=a.extractLsb' 64 64 := (writeHash_words z a 0xffe838 wr _).trans (by rfl)
  have hp:t.getReg .x13=s.getReg .x13+24 := by cases o <;> rfl
  have inc:t.getReg .x14=s.getReg .x14+s.getReg .x16 := by cases o <;> rfl
  have pi:t.getReg .x18=half (s.getReg .x18):=by cases o <;> rfl
  have branch:t.pc=(if s.getReg .x13+24=s.getReg .x15 then 0x1fc0 else 0x1f90) := by
    cases o <;> change resume.res.pc.eval _=_
    all_goals simp only [resume.res,E.eval,BinOp.eval,CmpOp.eval];simp [writeHash];rfl
  have advance:iter l j+0x10000000=iter l (j+1) := by
    unfold iter W
    rw [show (0x10000000:Word)=BitVec.ofNat 64 268435456 from rfl,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64);ring
  refine ⟨by simpa only [h.ptr] using branch, hp.trans (congrArg (·+24) h.ptr),
     inc.trans (by rw [h.lowHead,h.stride,advance]),?_,lo,hi,rfl,?_,?_⟩
  · rw [pi,h.idx];exact (by decide +kernel : ∀ i:Fin 1024,half (W i.val) = W (i.val/2)) ix
  · intro r hr;cases o <;> cases r <;> first | cases (show false=true from hr) | exact h.spReg.symm | rfl
  · intro ad ha
    change w.getMem ad=s.getMem ad
    rw [writeHash_frame_outside z a ad 0xffe838 wr (by decide) (by change ad.toNat<0xffe838 ∨ 0xffe850<ad.toNat;omega)]
    apply (result_frame_outside_constants issue.res v 0xffe858 0xffe898 ad (by omega) (by decide +kernel)).trans
    cases o <;> rfl

private theorem chosen_regs (s:MachineState) (o:Bool) {r:Reg}
    (hr:r∈[Reg.x2,.x9,.x14,.x18]) : (chosen s o).getReg r=s.getReg r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> cases o <;> rfl

theorem step (ans:Tape) (i:Nat) (s:MachineState) (l j:Nat) (ix:Fin 1024) (pos:Fin 180) (tree:Word)
    (x y:Node129) (hl:l<4) (hj:j<10) (h:Control s l j ix pos tree)
    (left:s.getReg .x11=x.1 ∧ s.getReg .x10=x.2.1 ∧ s.getReg .x12=topBit64 x.2.2)
    (right:s.getMem (VerifyWirePayload.slot pos)=y.1 ∧ s.getMem (VerifyWirePayload.slot pos+8)=y.2.1 ∧
      s.getMem (VerifyWirePayload.slot pos+16)=topBit64 y.2.2) :
    let o:=test ix.val
    let q:=Frames.pairRequest 2 l (ix.val/2) j tree (kid o x y) (kid2 o x y)
    let a:=ans i q
    let t:=result s o a
    ∃ k c, Trace Images.verifyImage ans i s k c 1 1 t ∧ k≤40 ∧ c≤169 ∧ Effect s t l j ix pos a := by
  intro o q a t
  let u:=select.res.toState s
  let v:=chosen s o
  let z:=atHash s o
  let w:=writeHash z a
  obtain ⟨pre,pc,ya,yb,yc,xa,xb,xc⟩:=choose s pos ix x y h.pc h.ptr h.idx left right
  obtain ⟨orderRun,ord,aa,ab,atop,ba,bb,btop⟩:=order o u x y pc ya yb yc xa xb xc
  have rc {r:Reg} (hr:r∈[Reg.x2,.x9,.x14,.x18]):v.getReg r=s.getReg r := by
    exact chosen_regs s o hr
  have ins:HashInput v l j ix.val tree (kid o x y) (kid2 o x y) :=
    ⟨ord,(rc (by decide)).trans h.spReg,(rc (by decide)).trans h.lowHead,(rc (by decide)).trans h.idx,
      (rc (by decide)).trans h.addr,aa,ab,atop,ba,bb,btop⟩
  obtain ⟨req,fetch,service,dstR,ixR,valid,eq⟩:=packet v l j ix tree _ _ hl hj ins
  have ev:Trace Images.verifyImage ans i z 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 w :=
    Trace.oneHash fetch service valid eq (show 0<6 by decide)
  have after:Steps Images.verifyImage w 6 6 t :=
    block_steps resume (codeAt_drop Images.verifyImage 0x1f78 990 rfl (by decide)) trivial (pin_entry (init_entry w rfl) rfl)
  have all:=(Trace.ordinary ((pre.trans orderRun).trans req) ev).trans (Trace.ofSteps after)
  have count:(if o then 3 else 7)≤7:=by cases o <;> decide
  exact ⟨_,_,all,by omega,by change _+130+6≤169;omega,effect s o a l j ix pos tree h⟩

end ShrincsGolfCandidate.Sparse2928.VerifyUpperParent
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperParent.step
