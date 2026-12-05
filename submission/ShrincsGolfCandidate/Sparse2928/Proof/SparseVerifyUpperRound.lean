import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperOpening
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperRound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open VerifyWotsDigitStep VerifyUpperBlocks VerifyUpperOpen VerifyUpperOpening
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

def j22 {l : Fin 4} (j : Fin (htL l)) : Fin 22 :=
  ⟨j.val, by have h:htL l≤22:=(by decide +kernel : ∀ l:Fin 4,htL l≤22) l;omega⟩
def w71 (l : Fin 4) : Fin 71 := ⟨htW l-1,(by decide +kernel : ∀ l:Fin 4,htW l-1<71) l⟩
def digit {l: Fin 4} (lo hi : Word) (j:Fin (htL l)) : Fin 71 :=
  ⟨extractDigit l lo hi j,by have := extractDigit_le_w_sub_one l lo hi j;have bound:= (w71 l).isLt;change htW l-1<71 at bound;omega⟩
def nbase (l:Fin 4) : Fin 180 := ⟨PublicVerify.htStart l,(by decide +kernel : ∀ l:Fin 4,PublicVerify.htStart l<180) l⟩
def nix {l:Fin 4} (j:Fin (htL l)) : Fin 180 := ⟨PublicVerify.htStart l+j.val, by have := PublicVerify.htEnd l;omega⟩

structure Control (s : MachineState) (l : Fin 4) (leaf : Nat) (tree : Word) : Prop where
  stack : s.getReg .x2=sp
  stride : s.getReg .x6=0x200000000
  address : s.getReg .x9=tree
  cap : s.getReg .x15=W (w71 l).val
  zeros : s.getReg .x16=0xffe878
  header : s.getReg .x17=VerifyUpperChain.base l.val leaf 0 0
  nodePtr : s.getReg .x19=VerifyWirePayload.slot (nbase l)
  digitPtr : s.getReg .x20=0xffea88
  len : s.getReg .x23=W (htL l)
  ends : s.getReg .x24=VerifyUpperStore.arrayBase

def endpoint (s:MachineState) (j:Nat) (x : Node129) : Prop :=
  s.getMem (VerifyUpperStore.slot j)=x.1 ∧ s.getMem (VerifyUpperStore.slot j+8)=x.2.1 ∧
    s.getMem (VerifyUpperStore.slot j+16)=topBit64 x.2.2

def keep (r : Reg) : Bool := r∉[Reg.x5,.x7,.x10,.x11,.x12,.x14,.x28,.x29]

structure Result (s t : MachineState) (j:Fin 22) (len:Nat) (x:Node129) : Prop where
  pc : t.pc=if j.val+1=len then 0x1e04 else 0x1d68
  jr : t.getReg .x14=W (j.val+1)
  regs : ∀ r, keep r=true → t.getReg r=s.getReg r
  endAt : endpoint t j.val x
  frame : ∀ a:Word,(a.toNat<dst ∨ 0xffe898≤a.toNat) → a≠VerifyUpperStore.slot j.val →
     a≠VerifyUpperStore.slot j.val+8 → a≠VerifyUpperStore.slot j.val+16 → t.getMem a=s.getMem a

private theorem frozen (r:Reg) (hr:keep r=true) : r∉[Reg.x7,.x14] ∧ VerifyUpperOpening.keep r=true ∧
    r∉[Reg.x10,.x28] := by cases r <;> first | cases (show false=true from hr) | decide +kernel

theorem run (ans:Tape) (index : Nat) (s:MachineState) (p:Wire.Decoded) (l:Fin 4) (j:Fin (htL l))
    (leaf:Nat) (leafSmall:leaf<1024) (tree lo hi:Word) (c:Control s l leaf tree) (pc:s.pc=0x1d68)
    (jr:s.getReg .x14=W j.val)
    (dr:VerifyDecodeReadback.read32 s.mem (VerifyWotsBodies.slot j.val)=(W (extractDigit l lo hi j)).truncate 32)
    (ndata:let a:=VerifyWirePayload.slot (nix j); let x:=p.nodes (nix j)
      s.getMem a=x.1 ∧ s.getMem (a+8)=x.2.1 ∧ s.getMem (a+16)=topBit64 x.2.2) :
    let d:=(digit lo hi j).val
    let out:=VerifyUpperChain.chainOn ans index l.val leaf j.val tree ((w71 l).val-d) (p.nodes (nix j)) d
    ∃ ns cs t,Trace Images.verifyImage ans index s ns cs d d t ∧ ns≤28+17*d ∧ cs≤28+146*d ∧ Result s t (j22 j) (htL l) out := by
  intro d out
  let dj:=digit lo hi j
  let k:=j22 j
  let v:=digitAfter s
  obtain ⟨rd,vd,vm,vr⟩:=VerifyUpperOpen.digit s k dj pc jr c.digitPtr dr
  have ptr : VerifyWirePayload.slot (nbase l)+nodeOffset j.val=VerifyWirePayload.slot (nix j) := by
    exact (by decide +kernel : ∀ l:Fin 4,∀ j:Fin (htL l),
      VerifyWirePayload.slot (nbase l)+nodeOffset j.val=VerifyWirePayload.slot (nix j)) l j
  have input : Inputs v l.val leaf k (w71 l) dj (nix j) (nbase l) tree (p.nodes (nix j)) :=
    ⟨rfl,c.stack,c.zeros,c.header,jr,c.cap,vd,c.nodePtr,c.nodePtr ▸ ptr,ndata,c.address,c.stride⟩
  obtain ⟨n,cy,u,opening,nb,cb,o,fr⟩:=VerifyUpperOpening.run ans index v l.val leaf k (w71 l) dj (nix j)
    (nbase l) tree (p.nodes (nix j)) input l.isLt leafSmall (extractDigit_le_w_sub_one ..)
  have ur : ∀ r,VerifyUpperOpening.keep r=true → r∉[Reg.x10,.x28] → u.getReg r=s.getReg r :=
    fun r h rh=>(fr.reg r h).trans (vr r rh)
  have ub : u.getReg .x24=VerifyUpperStore.arrayBase := (ur _ (by decide) (by decide)).trans c.ends
  have uj : u.getReg .x14=W j.val := (ur _ (by decide) (by decide)).trans jr
  have ul : u.getReg .x23=W (htL l) := (ur _ (by decide) (by decide)).trans c.len
  let t:=VerifyUpperStore.store.res.toState u
  have finish:=VerifyUpperStore.steps u k o.pc ub o.off
  have progress:=VerifyUpperStore.progress u k ⟨htL l,(by decide +kernel : ∀ l:Fin 4,htL l<23) l⟩ uj ul
  have mem:=VerifyUpperStore.mem u k o.off
  refine ⟨_,_,t,(Trace.ordinary rd opening).trans (Trace.ofSteps finish),?_,?_,⟨progress.2,progress.1,?_,?_,?_⟩⟩
  · change 6+(n+3)≤28+17*d;change n≤19+17*d at nb;omega
  · change 3+cy+6≤28+146*d;change cy≤19+146*d at cb;omega
  · intro r hr;obtain ⟨h1,h2,h3⟩:=frozen r hr
    exact (VerifyUpperStore.regs u ub r h1).trans (ur r h2 h3)
  · have neq : VerifyUpperStore.slot k.val≠VerifyUpperStore.slot k.val+8 ∧
        VerifyUpperStore.slot k.val≠VerifyUpperStore.slot k.val+16 ∧
        VerifyUpperStore.slot k.val+8≠VerifyUpperStore.slot k.val+16 :=
      (by decide +kernel : ∀ k:Fin 22, VerifyUpperStore.slot k.val≠VerifyUpperStore.slot k.val+8 ∧
        VerifyUpperStore.slot k.val≠VerifyUpperStore.slot k.val+16 ∧
        VerifyUpperStore.slot k.val+8≠VerifyUpperStore.slot k.val+16) k
    obtain ⟨h1,h2,h3⟩:=neq
    change t.getMem (VerifyUpperStore.slot k.val)=_ ∧ t.getMem (VerifyUpperStore.slot k.val+8)=_ ∧
      t.getMem (VerifyUpperStore.slot k.val+16)=_
    simp only [t,mem,h1,h2,h3,if_pos]; exact ⟨o.lo,o.hi,o.top⟩
  · intro a ha n0 n8 n16
    change (VerifyUpperStore.store.res.toState u).getMem a=_
    rw [mem,if_neg n16,if_neg n8,if_neg n0]
    exact (fr.mem a ha).trans rfl

end ShrincsGolfCandidate.Sparse2928.VerifyUpperRound
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperRound.run
