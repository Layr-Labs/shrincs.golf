import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperParentStep
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperClimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyUpperParent VerifyWotsDigitStep
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

def offset (l:Fin 4):Nat:=PublicVerify.htStart l+htL l
def ptr (l:Fin 4) (j:Nat):Word:=W (0xffecd8+24*(offset l+j))
def ix (leaf j:Nat):Nat:=leaf/2^j
def sibling (l:Fin 4) (j:Fin (htH l)):Fin 180:=
  ⟨offset l+j.val,by have :=PublicVerify.htEnd l;have :=j.isLt;unfold offset;omega⟩

def root (ans:Tape) (index:Nat) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree:Word) (initial:Node129):Nat→Node129
  | 0=>initial
  | j+1=>
    let own:=root ans index p l leaf tree initial j
    if h:j<htH l then
      let sib:=p.nodes (sibling l ⟨j,h⟩)
      let o:=test (ix leaf j)
      Frames.asWide (loNode (ans (index+j) (Frames.pairRequest 2 l.val (ix leaf j/2) j tree
        (kid o own sib) (kid2 o own sib))))
    else own

def valAt (s:MachineState) (x:Node129):Prop:=
  s.getReg .x11=x.1 ∧ s.getReg .x10=x.2.1 ∧ s.getReg .x12=topBit64 x.2.2

def unchanged (s t:MachineState):Prop:=
  ∀ ad:Word,(ad.toNat<0xffe838 ∨ 0xffe898≤ad.toNat) → t.getMem ad=s.getMem ad

def Siblings (s:MachineState) (p:Wire.Decoded) (l:Fin 4):Prop:=∀ i:Fin (htH l),
  let pos:=sibling l i
  let y:=p.nodes pos
  s.getMem (VerifyWirePayload.slot pos)=y.1 ∧ s.getMem (VerifyWirePayload.slot pos+8)=y.2.1 ∧
    s.getMem (VerifyWirePayload.slot pos+16)=topBit64 y.2.2

structure Summary (s t:MachineState) (l:Fin 4) (leaf j:Nat) (cur:Node129):Prop where
  pc:t.pc=(if j=htH l then 0x1fc0 else 0x1f90)
  address:t.getReg .x13=ptr l j
  header:t.getReg .x14=iter l.val j
  indexReg:t.getReg .x18=W (ix leaf j)
  value:valAt t cur
  regs:∀ r,kept r=true→t.getReg r=s.getReg r
  memory:unchanged s t

private theorem pointer (l:Fin 4) (j:Fin (htH l)):VerifyWirePayload.slot (sibling l j)+16=ptr l j.val:=by
  revert l j;decide +kernel
private theorem next_ptr (l:Fin 4) (j:Fin (htH l)):ptr l j.val+24=ptr l (j.val+1):=by
  revert l j;decide +kernel
private theorem is_end (l:Fin 4) (j:Fin (htH l)):ptr l (j.val+1)=ptr l (htH l) ↔ j.val+1=htH l:=by
  revert l j;decide +kernel

theorem run (ans:Tape) (index:Nat) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree:Word) (initial:Node129)
    (s:MachineState) (pc:s.pc=0x1f90) (spReg:s.getReg .x2=VerifyUpperBlocks.sp)
    (x9:s.getReg .x9=tree) (x13:s.getReg .x13=ptr l 0) (x14:s.getReg .x14=iter l.val 0)
    (x15:s.getReg .x15=ptr l (htH l)) (x16:s.getReg .x16=0x10000000) (x18:s.getReg .x18=W leaf)
    (small:leaf<1024) (reads:Siblings s p l) (input:valAt s initial) (n:Nat) (lim:n≤htH l):
    ∃ k c t,Trace Images.verifyImage ans index s k c n n t ∧ k≤40*n ∧ c≤169*n ∧
      Summary s t l leaf n (root ans index p l leaf tree initial n):=by
  induction n with
  | zero=>
    have nz:0≠htH l:=(by decide +kernel :∀l:Fin 4,0≠htH l) l
    exact ⟨0,0,s,Trace.empty _ _,by decide,by decide,⟨pc.trans (if_neg nz).symm,x13,x14,by simpa [ix] using x18,
      input,fun _ _=>rfl,fun _ _=>rfl⟩⟩
  | succ n ih=>
    have lt:n<htH l:=by omega
    let j:Fin (htH l):=⟨n,lt⟩
    let pos:=sibling l j
    let kix:Fin 1024:=⟨ix leaf n,lt_of_le_of_lt (Nat.div_le_self _ _) small⟩
    let own:=root ans index p l leaf tree initial n
    obtain ⟨ks,cs,u,before,bk,bc,prior⟩:=ih (by omega)
    have ctrl:Control u l.val n kix pos tree:=
      ⟨prior.pc.trans (if_neg (by omega)),(prior.regs _ (by decide)).trans spReg,
       prior.address.trans (pointer l j).symm,prior.indexReg,prior.header,(prior.regs _ (by decide)).trans x9,
       (prior.regs _ (by decide)).trans x16⟩
    have high (a:Fin 180) : (VerifyWirePayload.slot a).toNat≥0xffe898 ∧
        (VerifyWirePayload.slot a+8).toNat≥0xffe898 ∧ (VerifyWirePayload.slot a+16).toNat≥0xffe898 :=
      by revert a;decide +kernel
    have sub:=reads j
    have bound:htH l≤10:=(by decide +kernel :∀l:Fin 4,htH l≤10) l
    obtain ⟨ke,ce,path,bke,bce,e⟩:=step ans (index+n) u l.val n kix pos tree own (p.nodes pos)
      l.isLt (by omega) ctrl prior.value
      ⟨(prior.memory _ (.inr (high pos).1)).trans sub.1,(prior.memory _ (.inr (high pos).2.1)).trans sub.2.1,
        (prior.memory _ (.inr (high pos).2.2)).trans sub.2.2⟩
    have finish:u.getReg .x15=ptr l (htH l):=(prior.regs _ (by decide)).trans x15
    have addr:VerifyWirePayload.slot pos+16+24=ptr l (n+1):=(congrArg (·+24) (pointer l j)).trans (next_ptr l j)
    have nextIx: ix leaf n/2=ix leaf (n+1):=by simp [ix,Nat.div_div_eq_div_mul,pow_succ]
    refine ⟨ke+ks,cs+ce,_,before.trans path,by omega,by omega,⟨?_,e.ptr.trans addr,e.header,
      e.ixReg.trans (congrArg W nextIx),?_,fun r hr=>(e.regs r hr).trans (prior.regs r hr),
      fun a ha=>(e.mem a ha).trans (prior.memory a ha)⟩⟩
    · rw [e.pc,addr,finish]
      exact if_congr (is_end l j) rfl rfl
    · simp only [root,lt,dif_pos,valAt,Frames.asWide,loNode,topBit64]
      exact ⟨e.lo,e.hi,e.top⟩

end ShrincsGolfCandidate.Sparse2928.VerifyUpperClimb
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperClimb.run
