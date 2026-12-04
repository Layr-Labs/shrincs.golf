import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperStore

namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperOpening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open VerifyWotsDigitStep VerifyUpperBlocks VerifyUpperOpen VerifyUpperEnter

def keep (r : Reg) : Bool := r∉[Reg.x5,.x7,.x10,.x11,.x12,.x28,.x29]
structure Frame (s t : MachineState) : Prop where
  reg : ∀ r, keep r=true → t.getReg r=s.getReg r
  mem : ∀ a : Word, (a.toNat<dst ∨ 0xffe898≤a.toNat) → t.getMem a=s.getMem a

structure Output (s : MachineState) (j : Fin 22) (x : Node129) : Prop where
  pc : s.pc=0x1d58
  off : s.getReg .x7=nodeOffset j.val
  lo : s.getReg .x10=x.1
  hi : s.getReg .x11=x.2.1
  top : s.getReg .x12=topBit64 x.2.2

structure Inputs (s : MachineState) (l i : Nat) (j : Fin 22) (w d : Fin 71) (ix start : Fin 180)
    (tree : Word) (x : Node129) : Prop where
  pc : s.pc=0x1d7c
  stack : s.getReg .x2=sp
  buf : s.getReg .x16=0xffe878
  header : s.getReg .x17=VerifyUpperChain.base l i 0 0
  jr : s.getReg .x14=W j.val
  cap : s.getReg .x15=W w.val
  count : s.getReg .x28=W d.val
  baseR : s.getReg .x19=VerifyWirePayload.slot start
  ptr : s.getReg .x19+nodeOffset j.val=VerifyWirePayload.slot ix
  data : s.getMem (VerifyWirePayload.slot ix)=x.1 ∧ s.getMem (VerifyWirePayload.slot ix+8)=x.2.1 ∧
      s.getMem (VerifyWirePayload.slot ix+16)=topBit64 x.2.2
  address : s.getReg .x9=tree
  stride : s.getReg .x6=0x200000000

theorem node_frame (s:MachineState) (stack:s.getReg .x2=sp) (buf:s.getReg .x16=0xffe878) :
    Frame s (node.res.toState s) := by
  constructor
  · intro r hr
    cases r <;> first | cases (show false=true from hr) | exact stack.symm | exact buf.symm | rfl
  · intro a h
    apply nodeFrame
    change a.toNat<0xffe838 ∨ 0xffe898≤a.toNat at h;omega

theorem head_frame (s:MachineState) : Frame s (setHead.res.toState s) := by
  constructor
  · intro r hr
    cases r <;> first | cases (show false=true from hr) | rfl
  · intros;rfl

theorem Frame.trans {s t u:MachineState} (f:Frame s t) (g:Frame t u) : Frame s u :=
  ⟨fun r hr=>(g.reg r hr).trans (f.reg r hr),fun a ha=>(g.mem a ha).trans (f.mem a ha)⟩

private theorem of_chain {s t:MachineState} (f:VerifyUpperChain.Frame s t) : Frame s t := by
  constructor
  · intro r hr
    apply f.regs
    cases r <;> first | cases (show false=true from hr) | rfl
  · intro a ha
    change a.toNat<0xffe838 ∨ 0xffe898≤a.toNat at ha
    apply f.mem <;> norm_num [dst,src] <;> omega

theorem run (ans:Tape) (index:Nat) (s:MachineState) (l leaf:Nat) (j:Fin 22)
    (w d:Fin 71) (ix start:Fin 180) (tree:Word) (x:Node129)
    (h:Inputs s l leaf j w d ix start tree x) (hl:l<4) (hi:leaf<1024) (le:d.val≤w.val) :
    ∃ ns cs t, Trace Images.verifyImage ans index s ns cs d.val d.val t ∧
      ns≤19+17*d.val ∧ cs≤19+146*d.val ∧
      Output t j (VerifyUpperChain.chainOn ans index l leaf j.val tree (w.val-d.val) x d.val) ∧ Frame s t := by
  let a:=node.res.toState s
  let b:=setHead.res.toState a
  have af:=node_frame s h.stack h.buf
  have offA:=off s j h.jr
  obtain ⟨dn,limit⟩:=d
  cases dn with
  | zero =>
    have pr:=node_steps s j start h.baseR h.jr h.stack h.buf h.pc
    have xyz:=source s ix j h.jr h.ptr x h.data
    have endPC:a.pc=0x1d58 := (afterNode_pc s).trans (if_pos h.count)
    exact ⟨13,13,a,Trace.ofSteps pr,by norm_num,by norm_num,⟨endPC,offA,xyz.1,xyz.2.1,xyz.2.2⟩,af⟩
  | succ n =>
    obtain ⟨pr,bp,bstate⟩:=chain s l leaf j w n le ix start tree x h.pc h.stack h.buf h.header h.jr
      h.cap h.count h.baseR h.ptr h.data h.address h.stride
    have tail:w.val-(n+1)+n+1≤70:=by have := w.isLt;change n+1≤w.val at le;omega
    obtain ⟨u,walk,up,state,fr⟩:=VerifyUpperChain.walk ans index b l leaf j.val (w.val-(n+1)) n tree x
      bstate bp hl hi j.isLt tail
    let t:=u.setPC 0x1d58
    have done:=VerifyUpperStore.link u up
    have run:= (Trace.ordinary pr walk).trans (Trace.ofSteps done)
    have offU : u.getReg .x7=nodeOffset j.val := (fr.regs .x7 (by decide)).trans offA
    refine ⟨_,_,t,run,?_,?_,⟨rfl,offU,state.lowerWord,state.upperWord,state.topWord⟩,?_⟩
    · change 1+(17*(n+1)+18)≤19+17*(n+1);omega
    · change 18+146*(n+1)+1≤19+146*(n+1);omega
    · have uf:=af.trans (head_frame a) |>.trans (of_chain fr)
      exact ⟨uf.reg,uf.mem⟩

end ShrincsGolfCandidate.Sparse2928.VerifyUpperOpening
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperOpening.run
