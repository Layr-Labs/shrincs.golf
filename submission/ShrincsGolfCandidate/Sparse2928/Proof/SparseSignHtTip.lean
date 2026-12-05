import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtSeedDraw
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtSeedLoad
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtSeedChoice
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtWalkValue
namespace ShrincsGolfCandidate.Sparse2928.SignHtTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

structure Input (s:MachineState) (sk:SecretKey) (l:Fin 4) (i:Nat) (j:Fin 22) (len rem:Fin 71)
    (hit:Bool) (tree:Word) : Prop extends SignHtSeedHead.Input s sk l.val i j.val tree where
  selected:s.getReg .x21=if hit then 1 else 0
  count:s.getReg .x23=W len.val
  pad:s.getReg .x25=0xffdcb8
  mask:s.getMem 0xff7a00=(-1)
  save:s.getMem 0xff7a50=SignTreeEntry.savedSlots l
  ptr:s.getMem 0xff79f8=0xffdf18
  word:s.getWord32 (SignHtSeedChoice.loc j.val)=(W rem.val).truncate 32

def words (ans:Tape) (atCall:Nat) (sk:SecretKey) (l:Fin 4) (i:Nat) (j:Fin 22) (len rem:Fin 71) (hit:Bool) (tree:Word) :=
  let a:=ans atCall (Frames.seedRequest (Frames.seed sk) 0 l.val i j.val tree)
  iterate ans (atCall+1) l.val i j.val (if hit then len.val-rem.val+1 else 0) tree 0 (loNode129 a) len.val

structure Output (s t:MachineState) (l:Fin 4) (j:Fin 22) (x: Node129 × Option Node129) : Prop where
  pc:t.pc=0x2364
  low:t.getReg .x10=x.1.1
  high:t.getReg .x11=x.1.2.1
  top:t.getReg .x12=topBit64 x.1.2.2
  off:t.getReg .x14=W (24*j.val)
  regs (r:Reg):SignHtSeedHead.holds r → t.getReg r=s.getReg r
  mem (a:Word):SignHtSeedDraw.protectedMem a → nonlane a (SignHtSeedLoad.index l j) → t.getMem a=s.getMem a
  opened (q:Fin 3) : t.getMem (lane (SignHtSeedLoad.index l j) q)=
    match x.2 with | none=>s.getMem (lane (SignHtSeedLoad.index l j) q) | some z=>which z q

private theorem digitOutside (j:Fin 22) : SignHtSeedDraw.protectedMem (alignToDword (SignHtSeedChoice.loc j.val)) :=by
  unfold SignHtSeedDraw.protectedMem;revert j;decide +kernel
private theorem sigOutside (j:Fin 180) (k:Fin 3) : SignHtSeedDraw.protectedMem (lane j k) :=by
  unfold SignHtSeedDraw.protectedMem;revert j k;decide +kernel

theorem run (ans:Tape) (atCall:Nat) (sk:SecretKey) (s:MachineState) (l:Fin 4) (i:Nat) (j:Fin 22) (len rem:Fin 71)
    (hit:Bool) (tree:Word) (hi:i<1024) (ok:rem.val≤len.val) (h:Input s sk l i j len rem hit tree) :
    ∃ t k c,Trace Images.signImage ans atCall s k c (1+len.val) (1+len.val) t ∧
      k≤192+28*len.val ∧ c≤321+157*len.val ∧ Output s t l j (words ans atCall sk l i j len rem hit tree) :=by
  obtain ⟨u,k,c,draw,kb,cb,ds⟩:=SignHtSeedDraw.run ans atCall s sk l.val i j.val tree l.isLt hi j.isLt h.toInput
  let a:=ans atCall (Frames.seedRequest (Frames.seed sk) 0 l.val i j.val tree)
  have word:u.getWord32 (SignHtSeedChoice.loc j.val)=(W rem.val).truncate 32:=by
    apply Eq.trans _ h.word
    exact congrArg (fun w=>extractWord32 w (byteOffset (SignHtSeedChoice.loc j.val)/4)) (ds.mem _ (digitOutside j))
  obtain ⟨v,idx,choice,idxb,g⟩:=SignHtSeedChoice.choose u j len rem hit ok ds.pc
    ((ds.regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.stack)
    ((ds.regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.selected)
    ((ds.regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.digitReg)
    ((ds.regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.count)
    ((ds.mem _ (by unfold SignHtSeedDraw.protectedMem;decide)).trans h.ptr) word
  let mark:=if hit then len.val-rem.val+1 else 0
  have hm:mark<72:=by dsimp [mark];split <;> have:=len.isLt <;> omega
  have regs (r:Reg) (hr:SignHtSeedHead.holds r) : v.getReg r=s.getReg r :=by
    apply (g.regs r ?_ ?_ ?_).trans (ds.regs r hr)
    all_goals intro eq;subst r;exact False.elim (absurd hr (by unfold SignHtSeedHead.holds;decide))
  have mem (w:Word):v.getMem w=u.getMem w:=congrArg (fun mm:Word→Word=>mm w) g.mem
  have input:SignHtSeedLoad.Input v l i j len.val mark tree a :=⟨g.pc,
    (regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.stack,(regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.buf,
    (regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.pad,(regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.one,
    (regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.digitReg,(regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.count,
    g.count,(g.regs _ (by decide) (by decide) (by decide)).trans ds.head,(regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.address,
    (mem _).trans ((ds.mem _ (by unfold SignHtSeedDraw.protectedMem;decide)).trans h.save),
    (mem _).trans ((ds.mem _ (by unfold SignHtSeedDraw.protectedMem;decide)).trans h.mask),
    (mem _).trans ds.lo,(mem _).trans ds.hi,(mem _).trans ds.top⟩
  obtain ⟨w,setup,st⟩:=SignHtSeedLoad.run v l i j len.val mark tree a input
  obtain ⟨t,kk,cc,tr,nb,nc,pc,values,frame⟩:=SignHtWalk.run ans (atCall+1) l.val i j.val mark tree 0 len.val (loNode129 a) w
    (SignHtSeedLoad.index l j) l.isLt hi j.isLt hm (by have:=len.isLt;omega) st.pc st.state
  have path:=draw.trans (Trace.ordinary (choice.trans setup) tr)
  have small (addr:Word) (safe:SignHtSeedDraw.protectedMem addr):w.getMem addr=s.getMem addr:=
    (st.mem addr safe.1).trans ((mem addr).trans (ds.mem addr safe))
  refine ⟨t,_,_,path,by omega,by omega,pc,values.low,values.high,values.top,(frame.regs _ (by decide)).trans st.offset,?_,?_,?_⟩
  · intro r hr;apply (frame.regs r ?_).trans ((st.regs r ?_).trans (regs r hr))
    all_goals cases r <;> first | rfl | exact False.elim (absurd hr (by unfold SignHtSeedHead.holds;decide))
  · intro addr prot nl
    have old:outside addr:=⟨by have:=prot.1;dsimp [src] at *;omega,prot.2⟩
    exact (frame.mem addr old nl).trans (small addr prot)
  · intro q
    have placed:=frame.value q
    change t.getMem (lane (SignHtSeedLoad.index l j) q) = (match (iterate ans (atCall+1) l.val i j.val mark tree 0 (loNode129 a) len.val).2 with | none=>_ | some z=>_) at placed ⊢
    split <;> rename_i eq <;> rw [eq] at placed
    · exact placed.trans (small _ (sigOutside _ _))
    · exact placed
end ShrincsGolfCandidate.Sparse2928.SignHtTip
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtTip.run
