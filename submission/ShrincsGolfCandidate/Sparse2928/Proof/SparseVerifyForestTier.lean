import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestClimbOwn
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestSiblingRun
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestMergeRun
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRuntime
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestTier
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows VerifyForestRuntime
open VerifyForestEdge (wn)
set_option maxRecDepth 16000
set_option maxHeartbeats 650000

structure Enter (s:MachineState) (k idx:Nat) (x:Node129) : Prop where
  pc : s.pc=0x1a28
  prev : s.getReg .x24=wn k
  index : s.getReg .x28=wn idx
  lo : s.getReg .x30=x.1
  hi : s.getReg .x29=x.2.1
  bit : s.getReg .x31=topBit64 x.2.2

def digitOrd (j:Fin 4):Fin 5:=⟨j.val,by omega⟩
noncomputable def digitWord (co:DigestGate.Coordinates) (l:Fin 11) (j:Fin 4) (bound:j.val<depth l.val) : Fin 12 :=
  ⟨rawDigit co l (digitOrd j),lt_of_le_of_lt (wordBound co l (digitOrd j) (Nat.le_of_lt bound)) (VerifyForestClimb.allowance l j).isLt⟩
noncomputable def calls (co:DigestGate.Coordinates) (l:Fin 11) (j:Fin 4) := count l j.val + rawDigit co l (digitOrd j)+1
noncomputable def value (ans:Tape) (n:Nat) (co:DigestGate.Coordinates) (p:Wire.Decoded) (l:Fin 11) (j:Fin 4) (i:Fin 16) (cur:Node129) : Node129 :=
  let cap:=count l j.val
  let d:=rawDigit co l (digitOrd j)
  let a:=address co l
  let x:=VerifyForestChain.chainOn ans n l.val i.val j.val a 0 cur cap
  let y:=VerifyForestChain.chainOn ans (n+cap) l.val (i.val^^^1) j.val a (cap-d) (p.nodes (slot l (digitOrd j))) d
  VerifyForestMerge.projected l j (ans (n+cap+d) (VerifyForestMerge.queryFor l i j a x y))

theorem run (ans:Tape) (n:Nat) (s:MachineState) (l:Fin 11) (j:Fin 4) (i:Fin 16)
    (co:DigestGate.Coordinates) (p:Wire.Decoded) (cur:Node129) (bound:j.val<depth l.val)
    (start:Enter s (j.val+1) i.val cur) (regs:Registers s l (address co l)) (cache:Cache s l co p) :
    let ch:=count l j.val + rawDigit co l (digitOrd j)
    let v:=value ans n co p l j i cur
    ∃ t k c,Trace Images.verifyImage ans n s k c (ch+1) (ch+1) t ∧ k≤85+17*ch ∧ c≤214+146*ch ∧
      t.pc=VerifyForestMerge.route j ∧ t.getReg .x24=wn j.val ∧ t.getReg .x28=wn (i.val/2) ∧
      t.getReg .x30=v.1 ∧ t.getReg .x29=v.2.1 ∧ t.getReg .x31=topBit64 v.2.2 ∧
      Registers t l (address co l) ∧ Cache t l co p ∧ (∀a:Word,safe a→t.getMem a=s.getMem a) := by
  intro ch v
  let cap:=VerifyForestClimb.allowance l j
  let d:=digitWord co l j bound
  let a:=address co l
  let r:=p.nodes (slot l (digitOrd j))
  let own:=VerifyForestChain.chainOn ans n l.val i.val j.val a 0 cur cap.val
  let peer:=VerifyForestChain.chainOn ans (n+cap.val) l.val (i.val^^^1) j.val a (cap.val-d.val) r d.val
  have need:VerifyForestClimb.Need s l j i a cur :=⟨start.pc,regs.stack,regs.zeros,regs.addr,regs.stride,regs.ten,
    regs.tag,start.prev,regs.three,regs.row,start.index,start.lo,start.hi,start.bit⟩
  obtain ⟨o,ko,cc,trOwn,koB,coB,opc,ol,oh,ob,maxReg,prev,coord,lev,oframe⟩:=VerifyForestClimb.reach ans n s l j i a cur need
  have keptOwn (rr:Reg) (b:active rr=true) : o.getReg rr=s.getReg rr := oframe.regs _ (by cases rr <;> first | cases (show false=true from b) | rfl)
  have oreg:=regs.move keptOwn
  have ocache:=cache.move oframe.mem
  obtain ⟨nl,nh,nb⟩:=ocache.nodes (digitOrd j)
  have idxo:o.getReg .x28=wn i.val :=(oframe.regs _ (by decide)).trans start.index
  have ptrs:VerifyForestSibling.Pointers o l j := ⟨opc,oreg.stack,oreg.mask,oreg.nodes,oreg.zeros,oreg.slotBase,lev,oreg.digitBase⟩
  have sn:VerifyForestSibling.Need o l j i cap d a r := ⟨ptrs,idxo,maxReg,oreg.stride,oreg.tag,coord,oreg.addr,
    ocache.digits (digitOrd j) (Nat.le_of_lt bound),nl,nh,nb⟩
  obtain ⟨b,kb,cb,tb,kbB,cbB,bpc,bl,bh,bb,bframe⟩:=
    VerifyForestSibling.reach ans (n+cap.val) o l j i cap d a r sn (wordBound co l (digitOrd j) (Nat.le_of_lt bound))
  have br (rr:Reg) (b':active rr=true) : b.getReg rr=o.getReg rr := bframe.regs _ (by cases rr <;> first | cases (show false=true from b') | rfl)
  have breg:=oreg.move br
  have bcache:=ocache.move bframe.mem
  have bn:VerifyForestMerge.Need b l i j a own peer := ⟨bpc,breg.addr,breg.stack,breg.mask,breg.one,
     (bframe.regs _ (by decide)).trans prev,breg.tagPair,(bframe.regs _ (by decide)).trans coord,
     (bframe.regs _ (by decide)).trans lev,breg.row,(bframe.regs _ (by decide)).trans idxo,
     (bframe.regs _ (by decide)).trans ol,(bframe.regs _ (by decide)).trans oh,(bframe.regs _ (by decide)).trans ob,bl,bh,bb⟩
  obtain ⟨km,cm,tm,kmB,cmB,mp,ml,mh,mb,mi,mframe⟩:=VerifyForestMerge.run ans (n+cap.val+d.val) b l i j a own peer bn
  have mr:=breg.move (fun rr ac=>mframe.regs rr (by cases rr <;> first | cases (show false=true from ac) | rfl))
  have tr:=trOwn.trans (tb.trans tm)
  refine ⟨_,(km+kb)+ko,cc+(cb+cm),?_,?_,?_,mp,(mframe.regs _ (by decide)).trans bn.level,mi,ml,mh,mb,mr,bcache.move mframe.mem,
    fun a ok=>(mframe.mem a ok).trans ((bframe.mem a ok).trans (oframe.mem a ok))⟩
  · change Trace _ _ _ _ _ _ (cap.val+d.val+1) (cap.val+d.val+1) _
    simpa only [Nat.add_assoc] using tr
  · change _≤85+17*(cap.val+d.val)
    change kb≤26+17*d.val at kbB;change ko≤17+17*cap.val at koB;omega
  · change _≤214+146*(cap.val+d.val)
    change cb≤26+146*d.val at cbB;change cc≤17+146*cap.val at coB;omega

end ShrincsGolfCandidate.Sparse2928.VerifyForestTier
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestTier.run
