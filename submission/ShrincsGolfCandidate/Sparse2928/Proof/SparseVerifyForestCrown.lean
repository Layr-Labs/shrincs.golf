import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestOuterStep
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestBoundary
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicVerify
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs
set_option maxRecDepth 14000
set_option maxHeartbeats 600000

structure Data (s : MachineState) (init : Fin 64) (addr : Word) (sib : Fin 6 → Node129) : Prop where
  value : s.getWord32 0xffeb10=initialWord init
  address : s.getMem reader=addr
  lo : ∀ j,s.getMem (ptr j.val-16)=(sib j).1
  hi : ∀ j,s.getMem (ptr j.val-8)=(sib j).2.1
  bit : ∀ j,s.getMem (ptr j.val)=topBit64 (sib j).2.2

theorem Data.preserve {s t i a nodes} (d : Data s i a nodes)
    (keep : ∀ u:Word,keepMem u → t.getMem u=s.getMem u) : Data t i a nodes := by
  constructor
  · change extractWord32 (t.getMem 0xffeb10) 0=_
    rw [keep _ (by unfold keepMem;decide +kernel)];exact d.value
  · exact (keep reader (by unfold keepMem;decide +kernel)).trans d.address
  · intro j;exact (keep _ (by revert j;unfold keepMem;decide +kernel)).trans (d.lo j)
  · intro j;exact (keep _ (by revert j;unfold keepMem;decide +kernel)).trans (d.hi j)
  · intro j;exact (keep _ (by revert j;unfold keepMem;decide +kernel)).trans (d.bit j)

def runPc (j : Nat) : Word := if j=6 then 0x1c68 else 0x1c30
structure Cursor (j : Nat) (s : MachineState) (cur : Node129) extends Stable s where
  pc : s.pc=runPc j
  stack : s.getReg .x2=sp
  readerReg : s.getReg .x18=reader
  pointer : s.getReg .x14=ptr j
  level : s.getReg .x13=BitVec.ofNat 64 j
  header : s.getReg .x17=hd j
  low : s.getReg .x11=cur.1
  high : s.getReg .x10=cur.2.1
  bit : s.getReg .x12=topBit64 cur.2.2

def onTape (ans : Tape) (i : Fin 64) (addr : Word) (sib : Fin 6 → Node129) :
    Nat → Nat → Nat → Node129 → Node129
  | 0,_,_,cur=>cur
  | fuel+1,j,n,cur=>if h:j<6 then
    let jj:Fin 6:=⟨j,h⟩
    let q:=pairQ jj i addr cur (sib jj)
    onTape ans i addr sib fuel (j+1) (n+1) (Frames.asWide (loNode (ans n q)))
    else cur

theorem run (ans : Tape) (i : Fin 64) (addr : Word) (sib : Fin 6 → Node129)
    (fuel j n : Nat) (s : MachineState) (cur : Node129) (bound : j+fuel≤6)
    (h : Cursor j s cur) (d : Data s i addr sib) :
    ∃ t k c, Trace Images.verifyImage ans n s k c fuel fuel t ∧ k≤44*fuel ∧ c≤173*fuel ∧
      Cursor (j+fuel) t (onTape ans i addr sib fuel j n cur) ∧ (∀ a:Word,keepMem a→t.getMem a=s.getMem a) := by
  induction fuel generalizing j n s cur with
  | zero => exact ⟨s,0,0,Trace.empty _ _,by decide,by decide,h,fun _ _=>rfl⟩
  | succ f ih =>
    have jl : j<6 := by omega
    let jj:Fin 6:=⟨j,jl⟩
    let o:=parity i jj
    let a:=ans n (pairQ jj i addr cur (sib jj))
    let t:=round s jj o a
    let x:=Frames.asWide (loNode a)
    have head : Head jj s := ⟨h.pc.trans (if_neg (by omega)),h.stack,h.readerReg,h.pointer,h.level⟩
    have val : Values jj s i addr cur (sib jj) := ⟨h.header,d.value,d.address,h.low,h.high,h.bit,d.lo _,d.hi _,d.bit _⟩
    obtain ⟨k,c,tr,kb,cb,pc,st,p,lev,header⟩:=step ans n jj s i addr cur (sib jj) head val h.toStable
    obtain ⟨_,_,_,_,_,stack,readerReg,_⟩:=nextRegs s jj o a
    obtain ⟨lo,hi,bit⟩:=raised s jj o a
    have advance : Cursor (j+1) t x := ⟨st,pc,stack,readerReg,p,lev,header,lo,hi,bit⟩
    have frame:=memory s jj o a
    obtain ⟨v,k',c',tail,kk,cc,done,fr⟩:=ih (j+1) (n+1) t x (by omega) advance (d.preserve frame)
    refine ⟨v,k'+k,c+c',?_,by omega,by omega,?_,fun a ha=>(fr a ha).trans (frame a ha)⟩
    · convert tr.trans tail using 1 <;> omega
    · rw [onTape,dif_pos jl,show j+(f+1)=j+1+f by omega]
      exact done

theorem beginRun (s : MachineState) (cur : Node129) (pc : s.pc=0x1b84) (stack:s.getReg .x2=sp)
    (out:s.getReg .x19=result) (rd:s.getReg .x18=reader) (sig:s.getMem (sp+8)=signature)
    (lo:s.getMem result=cur.1) (hi:s.getMem (result+8)=cur.2.1) (bit:s.getMem (result+16)=topBit64 cur.2.2) :
    let u:=VerifyForestBoundary.beginOuter.res.toState s
    Steps Images.verifyImage s 10 10 u ∧ Cursor 0 u cur ∧ (∀ a,u.getMem a=s.getMem a) := by
  intro u
  obtain ⟨steps,hd,header,stride,stop,out',lo',hi',bit',mem⟩:=VerifyForestBoundary.begin_steps s pc stack out rd sig
  exact ⟨steps,⟨⟨stride,stop,out'⟩,hd.pc,hd.stack,hd.readerReg,hd.pointer,hd.level,header,lo'.trans lo,hi'.trans hi,bit'.trans bit⟩,mem⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestOuter
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestOuter.run
