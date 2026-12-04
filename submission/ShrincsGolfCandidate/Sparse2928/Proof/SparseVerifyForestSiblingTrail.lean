import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestSiblingFrame
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestRows
open VerifyForestEdge (wn)
set_option maxRecDepth 18000
set_option maxHeartbeats 650000

structure Args (s:MachineState) (l:Fin 11) (j:Fin 4) (i:Fin 16) (cap d:Fin 12) (a:Word) (sib:Node129) : Prop where
  stack : s.getReg .x2=sp
  idx : s.getReg .x28=wn i.val
  face : s.getReg .x23=wn (768+4096*l.val)
  coord : s.getReg .x20=wn (2^28*j.val)
  stride : s.getReg .x17=0x200000000
  digit : s.getReg .x6=wn d.val
  cap : s.getReg .x15=wn cap.val
  lo : s.getReg .x11=sib.1
  hi : s.getReg .x10=sib.2.1
  bit : s.getReg .x12=topBit64 sib.2.2
  addr : s.getMem 0xffe850=a
  z4 : s.getMem 0xffe868=0
  z5 : s.getMem 0xffe870=0
  z6 : s.getMem 0xffe878=0
  z7 : s.getMem 0xffe880=0

theorem beginWalk (s:MachineState) (l:Fin 11) (j:Fin 4) (i:Fin 16) (cap d:Fin 12) (a:Word) (sib:Node129)
    (h:Args s l j i cap d a sib) (lim:d.val≤cap.val) :
    VerifyForestChain.State .sibling (warm.res.toState s) l.val (i.val^^^1) j.val (cap.val-d.val) d.val a sib := by
  have xor : ∀k:Fin 16,wn k.val ^^^1=wn (k.val^^^1) := by decide +kernel
  refine ⟨h.stack,h.stride,?_,h.digit,h.lo,h.hi,h.bit,h.addr,h.z4,h.z5,h.z6,h.z7⟩
  change ((((s.getReg .x28 ^^^ 1) <<< 16)+(s.getReg .x23+s.getReg .x20))+
      (BinOp.eval (.w .sub) (s.getReg .x15) (s.getReg .x6) <<< 33))=_
  rw [h.idx,xor,h.face,h.coord,h.cap,h.digit,VerifyForestEdge.subtract cap d lim,VerifyForestEdge.shifted,VerifyForestEdge.shifted]
  unfold VerifyForestChain.base wn;rw [←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add];congr 1;omega

theorem trail (ans:Tape) (n:Nat) (s:MachineState) (l:Fin 11) (j:Fin 4) (i:Fin 16) (cap d:Fin 12)
    (a:Word) (sib:Node129) (h:Args s l j i cap d a sib) (lim:d.val≤cap.val) (atPc:s.pc=if d.val=0 then 0x1b60 else 0x1b00) :
    let y:=VerifyForestChain.chainOn ans n l.val (i.val^^^1) j.val a (cap.val-d.val) sib d.val
    ∃ t k c,Trace Images.verifyImage ans n s k c d.val d.val t ∧ k≤7+17*d.val ∧ c≤7+146*d.val ∧
      t.pc=0x1b60 ∧ t.getReg .x11=y.1 ∧ t.getReg .x10=y.2.1 ∧ t.getReg .x12=topBit64 y.2.2 ∧ Frame s t := by
  intro y
  cases eq:d.val with
  | zero =>
    simp only [eq,if_true] at atPc
    have same:y=sib:=by simp only [y,eq,VerifyForestChain.chainOn]
    rw [same];exact ⟨s,0,0,Trace.empty _ _,by decide,by decide,atPc,h.lo,h.hi,h.bit,⟨fun _ _=>rfl,fun _ _=>rfl⟩⟩
  | succ z =>
    simp only [eq,Nat.succ_ne_zero,if_false] at atPc
    have bl:=block_steps warm (codeAt_drop Images.verifyImage 0x1b00 704 rfl (by decide)) trivial (init_entry s atPc)
    have st:=beginWalk s l j i cap d a sib h lim
    rw [eq] at st
    have val:∀v:Fin 16,v.val^^^1<16:=by decide +kernel
    obtain ⟨t,path,done,vals,fr⟩:=VerifyForestChain.walk ans n .sibling (warm.res.toState s) l.val (i.val^^^1) j.val _ z a sib st rfl l.isLt (val i)
      (by have:=j.isLt;omega) (by have:=cap.isLt;omega)
    have same:y=VerifyForestChain.chainOn ans n l.val (i.val^^^1) j.val a (cap.val-(z+1)) sib (z+1):=by simp only [y,eq]
    have blen:warm.res.steps=7 ∧ warm.res.cycles=7:=⟨rfl,rfl⟩
    refine ⟨_,_,_,Trace.ordinary bl path,by omega,by omega,done,?_,?_,?_,⟨?_,?_⟩⟩
    · rw [same];exact vals.lowerWord
    · rw [same];exact vals.upperWord
    · rw [same];exact vals.topWord
    · intro r kr
      have right:VerifyForestChain.keeps .sibling r=true:=by cases r <;> first | cases (show false=true from kr) | rfl
      have direct:(warm.res.toState s).getReg r=s.getReg r :=by cases r <;> first | cases (show false=true from kr) | rfl
      exact (fr.regs r right).trans direct
    · intro addr ok;exact fr.mem addr ok.1 (by rcases ok.2 with h|h;exact Or.inl h;exact Or.inr (by omega))

end ShrincsGolfCandidate.Sparse2928.VerifyForestSibling
