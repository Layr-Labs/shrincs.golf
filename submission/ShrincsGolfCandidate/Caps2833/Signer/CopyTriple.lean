import ShrincsGolfCandidate.Caps2833.Verify.Chain
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafChain
import ShrincsGolfCandidate.Caps2833.Signer.DigestOutput
import ShrincsGolfCandidate.Caps2833.Signer.HtControlBlocksA
import ShrincsGolfCandidate.Caps2833.Signer.ForestCanonicalDomain
import ShrincsGolfCandidate.Caps2833.PacketArith

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open SignLeaf.Chain
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev fromPtr (s : MachineState) := s.getReg .x13+s.getReg .x14*s.getReg .x26
abbrev toPtr (s : MachineState) := ((s.getReg .x10 <<< 32) >>>32)*s.getReg .x26+s.getReg .x17

def loaded (s : MachineState) (p : Word) : Verify.ChainModel.Node := (s.getMem p,s.getMem (p+8),s.getMem (p+16))

private theorem indexed (s : MachineState) (ch : Fin 23) (d : Fin 70) (k : Fin 86) (r0:s.getReg .x13=tap ch 0)
    (r1:s.getReg .x14=BitVec.ofNat 64 d.val) (str:s.getReg .x26=24#64) (inK:s.getReg .x10=BitVec.ofNat 64 k.val)
    (out:s.getReg .x17=0x11000#64) : fromPtr s=tap ch d ∧ toPtr s=dest k := by
  have hk:=k.isLt
  have lo : ((BitVec.ofNat 64 k.val <<< 32) >>>32)=BitVec.ofNat 64 k.val := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by decide)]
    simp [BitVec.toNat_ofNat];omega
  simp only [fromPtr,toPtr,r0,r1,str,inK,out,lo]
  constructor <;> simp only [tap,dest,show 24#64=BitVec.ofNat 64 24 from rfl,show 0x11000#64=BitVec.ofNat 64 0x11000 from rfl,
       ←BitVec.ofNat_mul,←BitVec.ofNat_add] <;> congr 1 <;> omega

theorem triple (s : MachineState) (pc:s.pc=0x1d48#64) (ch : Fin 23) (d : Fin 70) (k : Fin 86)
    (r0:s.getReg .x13=tap ch 0) (r1:s.getReg .x14=BitVec.ofNat 64 d.val) (str:s.getReg .x26=24#64)
    (inK:s.getReg .x10=BitVec.ofNat 64 k.val) (out:s.getReg .x17=0x11000#64) :
    Steps signImage s 12 18 (b1d48 s) ∧ (b1d48 s).pc=0x1d78#64 ∧
    loaded (b1d48 s) (dest k)=loaded s (tap ch d) ∧
    (∀x,x≠dest k→x≠dest k+8→x≠dest k+16→(b1d48 s).getMem x=s.getMem x) := by
  obtain ⟨ds,dt⟩:=indexed s ch d k r0 r1 str inK out
  have v0:=spans ch d k 0;have v1:=spans ch d k 1;have v2:=spans ch d k 2
  have g : accessValid (tap ch d) 8=true ∧ accessValid (dest k) 8=true:=⟨by simpa using v0.1,by simpa using v0.2.1⟩
  have dis (b a : Fin 3) : tap ch d+BitVec.ofNat 64 (8*b.val)≠dest k+BitVec.ofNat 64 (8*a.val) := by
    intro eq
    have H:=congrArg BitVec.toNat eq
    have upl:=(spans ch d k a).2.2
    have hc:=ch.isLt;have hd:=d.isLt;have hb:=b.isLt
    have val : (tap ch d+BitVec.ofNat 64 (8*b.val)).toNat=0x30000+24*(70*ch.val+d.val)+8*b.val := by
      simp only [tap,←BitVec.ofNat_add,BitVec.toNat_ofNat];exact Nat.mod_eq_of_lt (by omega)
    rw [val] at H;omega
  have fit (x : Word) : x+8≠x ∧ x+16≠x ∧ x+16≠x+8 := by
    constructor
    · intro e;have eq:=congrArg (·-x) e;simp at eq
    · constructor <;> intro e <;> have eq:=congrArg (·-x) e <;> simp at eq
  obtain ⟨a,b,c⟩:=fit (dest k)
  have ne0:tap ch d≠dest k+8:=by simpa using dis 0 1
  have ne1:tap ch d≠dest k+16:=by simpa using dis 0 2
  have ne2:tap ch d+8≠dest k+16:=dis 1 2
  change tap ch d≠dest k+8#64 at ne0
  change tap ch d≠dest k+16#64 at ne1
  change tap ch d+8#64≠dest k+16#64 at ne2
  have t8 : accessValid (tap ch d+8#64) 8=true:=v1.1
  have t16 : accessValid (tap ch d+16#64) 8=true:=v2.1
  have d8 : accessValid (dest k+8#64) 8=true:=v1.2.1
  have d16 : accessValid (dest k+16#64) 8=true:=v2.2.1
  simp only [fromPtr,toPtr] at ds dt
  refine ⟨b1d48_steps s pc ?_,rfl,?_,?_⟩
  · simp [Result.obligs,b1d48Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ds,dt,g.1,g.2,t8,t16,d8,d16,ne0,ne1,ne2]
  · simp [loaded,b1d48,Result.toState_getMem,b1d48Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,ds,dt,a,b,c,a.symm,b.symm,c.symm,ne0,ne1,ne2]
  · intro x x0 x8 x16
    change x≠dest k+8#64 at x8
    change x≠dest k+16#64 at x16
    simp [b1d48,Result.toState_getMem,b1d48Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,ds,dt,x0,x8,x16]

#print axioms triple
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open SignLeaf.Chain
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Cursors (s : MachineState) (ch stop k : Nat) : Prop where
  source : s.getReg .x13=tap ch 0
  stride : s.getReg .x26=24#64
  index : s.getReg .x10=BitVec.ofNat 64 k
  destBase : s.getReg .x17=0x11000#64
  current : s.getReg .x11=digits ch
  stopPtr : s.getReg .x12=digits stop

abbrev copied (s : MachineState) := b1d78 (b1d48 (b1d44 s))

theorem one (s : MachineState) (pc:s.pc=0x1d44#64) (ch : Fin 23) (d : Fin 70) (k : Fin 86) (stop : Nat)
    (live:ch.val<stop) (width:stop≤23) (cur:Cursors s ch stop k) (dig:s.getByte (digits ch)=BitVec.ofNat 8 d.val) :
    Steps signImage s 17 23 (copied s) ∧ (copied s).pc=(if ch.val+1=stop then 0x1d88#64 else 0x1d44#64) ∧
    Cursors (copied s) (ch.val+1) stop (k.val+1) ∧ loaded (copied s) (dest k)=loaded s (tap ch d) ∧
    (∀ x,(∀ i:Fin 3,x≠dest k+BitVec.ofNat 64 (8*i.val))→(copied s).getMem x=s.getMem x) := by
  let t:=b1d44 s
  let u:=b1d48 t
  obtain ⟨byte,next,rank,_⟩:=read s pc ch d ⟨cur.current,dig⟩
  obtain ⟨copy,atEnd,values,keep⟩:=triple t next ch d k cur.source rank cur.stride cur.index cur.destBase
  obtain ⟨step,branch,k',ch',tap',regs,mem⟩:=advance u atEnd ch stop k live width cur.index cur.current cur.stopPtr cur.source
  refine ⟨(byte.trans copy).trans step,branch,⟨tap',(regs .x26 (by decide)).trans cur.stride,k',
    (regs .x17 (by decide)).trans cur.destBase,ch',(regs .x12 (by decide)).trans cur.stopPtr⟩,?_,?_⟩
  · exact values
  · intro x outside
    have d0:x≠dest k:=by simpa using outside 0
    exact (mem x).trans (keep x d0 (outside 1) (outside 2))

#check one
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignLeaf.Chain
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
def iter (s : MachineState) : Nat → MachineState
 | 0 => s
 | n+1 => iter (copied s) n

private theorem snapshot {s t : MachineState} (p : Word) (mem:∀i:Fin 3,t.getMem (p+BitVec.ofNat 64 (8*i.val))=s.getMem (p+BitVec.ofNat 64 (8*i.val))) :
    loaded t p=loaded s p := by
  unfold loaded
  exact Prod.ext (by simpa using mem 0) (Prod.ext (mem 1) (mem 2))

def DigitsAt (s : MachineState) (ds : Nat→Fin 70) (start stop : Nat) := ∀ j:Fin 23,start≤j.val→j.val<stop→s.getByte (digits j)=BitVec.ofNat 8 (ds j.val).val

theorem copy_all (s : MachineState) (ds : Nat→Fin 70) (ch k n : Nat)
    (pc:s.pc=(if n=0 then 0x1d88#64 else 0x1d44#64)) (cur:Cursors s ch (ch+n) k)
    (available:ch+n≤23) (capacity:k+n≤86) (dig:DigitsAt s ds ch (ch+n)) :
    Steps signImage s (17*n) (23*n) (iter s n) ∧ (iter s n).pc=0x1d88#64 ∧
    (∀j,j<n → loaded (iter s n) (dest (k+j))=loaded s (tap (ch+j) (ds (ch+j)).val)) ∧
    (∀x,¬range k n x → (iter s n).getMem x=s.getMem x) := by
  induction n generalizing s ch k with
  | zero =>
    exact ⟨Steps.refl _,by simpa [iter] using pc,fun j hj=>False.elim (Nat.not_lt_zero _ hj),fun _ _=>rfl⟩
  | succ n ih =>
    let c:Fin 23:=⟨ch,by omega⟩
    let a:Fin 86:=⟨k,by omega⟩
    obtain ⟨step,branch,cursors,node,keep⟩:=one s (by simpa using pc) c (ds ch) a (ch+(n+1)) (by dsimp[c];omega) available cur (dig c (Nat.le_refl _) (by dsimp[c];omega))
    have hNext: (copied s).pc=(if n=0 then 0x1d88#64 else 0x1d44#64):=by
      have eq:(c.val+1=ch+(n+1))↔n=0:=by dsimp[c];omega
      simpa only [eq] using branch
    have stay (x : Word) (hi:0x20000≤x.toNat) : (copied s).getMem x=s.getMem x:=by
      apply keep x;intro i eq
      exact high_out k 1 (by omega) x hi ⟨0,by decide,i,by simpa using eq⟩
    have saved:DigitsAt (copied s) ds (ch+1) (ch+1+n):=by
      intro j start stop;rw [←dig j (by omega) (by omega)];unfold MachineState.getByte;rw [stay _ (digit_high j)]
    obtain ⟨tail,done,results,frame⟩:=ih (copied s) (ch+1) (k+1) hNext
      (by simpa only [c,a,show ch+1+n=ch+(n+1) by omega] using cursors) (by omega) (by omega) saved
    refine ⟨by simpa only [iter,Nat.mul_succ,Nat.add_comm] using step.trans tail,done,?_,?_⟩
    · intro j hj
      cases j with
      | zero =>
        have same:=snapshot (p:=dest k) (fun off=>frame _ (separate k n (by omega) off))
        simpa only [iter,Nat.add_zero] using same.trans node
      | succ j =>
        let ix:Fin 23:=⟨ch+1+j,by omega⟩
        have eq:=snapshot (p:=tap ix (ds ix.val).val) (fun off=>stay _ (path_high ix _ off))
        have v:=(results j (by omega)).trans eq
        simpa only [iter,ix,show k+1+j=k+(j+1) by omega,show ch+1+j=ch+(j+1) by omega] using v
    · intro x outside
      have q:=not_or.mp (fun h=>outside ((splitRange k n x).2 h))
      exact (frame x q.2).trans (keep x (fun i eq=>q.1 ⟨i,eq⟩))
#check copy_all
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Frame (s : MachineState) (tree : Word) : Prop where
  stack : s.getReg .x2=sp
  divisor : s.getReg .x21=36079#64
  res : s.getReg .x7=22193#64
  stride : s.getReg .x22=0x100000000#64
  nocapture : s.getReg .x24=0#64
  treeAt : s.getMem (source+8)=tree
  zero4 : s.getMem (source+32)=0#64
  zero5 : s.getMem (source+40)=0#64
  zero7 : s.getMem (source+56)=0#64

structure Invariant (s : MachineState) (header tree : Word) (node : ChainModel.Node) (n : Nat) extends Frame s tree where
  pc : s.pc = if n=0 then 0x1798#64 else 0x1898#64
  count : s.getReg .x25=BitVec.ofNat 64 n
  headerAt : s.getMem source=header
  nodeAt : (s.getReg .x10,s.getReg .x12,s.getReg .x11)=node

theorem advance_invariant (s : MachineState) (a : BitVec 256) {w tree : Word} {d : ChainModel.Node} {n : Nat}
    (pr : Invariant s w tree d (n+1)) (hi : n+1<2^64) :
    Invariant (advance s a) (w+0x100000000#64) tree (Projection.triple 49 a) n := by
  have stable:=advance_registers s a
  have same (off : Nat) (ok : off=8 ∨ off=32 ∨ off=40 ∨ off=56) :
      (advance s a).getMem (source+BitVec.ofNat 64 off)=s.getMem (source+BitVec.ofNat 64 off) := by
    rcases ok with rfl|rfl|rfl|rfl <;> apply advance_untouched s a pr.stack <;> decide
  obtain ⟨decrement,branch⟩:=advance_count s a
  have e : s.getReg .x25-1=BitVec.ofNat 64 n := by
    rw [pr.count,show (1 : Word)=BitVec.ofNat 64 1 from rfl,bv_ofNat_sub (by omega) hi,Nat.add_sub_cancel]
  have z : BitVec.ofNat 64 n=0#64 ↔ n=0 := by
    constructor
    · intro h;have x:=congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n<2^64)] at x;exact x
    · rintro rfl;rfl
  refine ⟨⟨(stable .x2 (by decide)).trans pr.stack,(stable .x21 (by decide)).trans pr.divisor,
    (stable .x7 (by decide)).trans pr.res,(stable .x22 (by decide)).trans pr.stride,
    (stable .x24 (by decide)).trans pr.nocapture,
    (same 8 (by decide)).trans pr.treeAt,(same 32 (by decide)).trans pr.zero4,
    (same 40 (by decide)).trans pr.zero5,(same 56 (by decide)).trans pr.zero7⟩,
    ?_,decrement.trans e,?_,advance_node _ _ pr.stack pr.divisor pr.res pr.nocapture⟩
  · simpa only [e,z] using branch
  · rw [advance_header _ _ pr.stack pr.stride,pr.headerAt]

theorem invariant_query {s : MachineState} {w tree : Word} {d : ChainModel.Node} {n : Nat}
    (pr : Invariant s w tree d n) : q s=ChainModel.query w tree d := by
  rw [← pr.nodeAt]
  unfold q ChainModel.query
  rw [pr.headerAt,pr.treeAt,pr.zero4,pr.zero5,pr.zero7]
  rfl

def Outside (a : Word) : Prop := a.toNat<destination.toNat ∨ source.toNat+64≤a.toNat

def Post (s t : MachineState) (tree : Word) (n : Nat) (ans : ChainModel.Node) (cost : ExecCost) := 
    t.pc=0x1798#64 ∧ (t.getReg .x10,t.getReg .x12,t.getReg .x11)=ans ∧
    Frame t tree ∧ RegsPreserved clobbered s t ∧ (∀ a,Outside a → t.getMem a=s.getMem a) ∧
    cost=⟨26*n,167*n,n,n⟩

theorem loop_run (n : Nat) (s : MachineState) (w tree : Word) (node : ChainModel.Node)
    (pr : Invariant s w tree node n) (hi : n<2^64) :
    SimRun keygenImage s (ChainModel.loop w tree node n) (26*n) (fun t ans c=>Post s t tree n ans c) := by
  induction n generalizing s w node with
  | zero =>
    rw [ChainModel.loop]
    apply (SimRun.of_steps_val node (Steps.refl (image:=keygenImage) s)).conseq (by decide)
    rintro t ans c ⟨rfl,rfl,rfl⟩ _
    exact ⟨pr.pc,pr.nodeAt,pr.toFrame,RegsPreserved.refl _ _,fun _ _=>rfl,rfl⟩
  | succ n ih =>
    have pc : s.pc=0x1898#64:=by simpa using pr.pc
    have hash:=round_run s pc pr.stack pr.divisor pr.res pr.nocapture
    rw [invariant_query pr] at hash
    rw [ChainModel.loop]
    have full:=hash.bind (m₂:=26*n)
      (ideal₂:=fun ans=>ChainModel.loop (w+0x100000000#64) tree (Projection.triple 49 ans) n)
      (P₂:=fun t _ _ u ans c=>Post t u tree n ans c) (fun t ans c h _=>by
      obtain ⟨rfl,rfl⟩:=h
      exact ih (advance s ans) (w+0x100000000#64) (Projection.triple 49 ans)
        (advance_invariant s ans pr hi) (by omega))
    apply full.conseq (by omega)
    rintro t ans c ⟨u,a,c1,c2,⟨rfl,rfl⟩,_,⟨pc',result,frame,regs,mem,rfl⟩,_,rfl⟩ _
    refine ⟨pc',result,frame,fun r h=>(regs r h).trans (advance_registers s a r h),
      fun z hz=>(mem z hz).trans (advance_frame s a pr.stack z hz),?_⟩
    simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms loop_run
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure DispatchArgs (s : MachineState) (w tree : Word) (node : ChainModel.Node) (d cap : Nat) extends Frame s tree where
  header : s.getMem source=w
  nodeAt : (s.getReg .x10,s.getReg .x12,s.getReg .x11)=node
  digit : s.getReg .x5=BitVec.ofNat 64 d
  capAt : s.getReg .x25=BitVec.ofNat 64 cap

def enter (s : MachineState) := b1878 (b1874 s)

theorem dispatch (s : MachineState) (pc:s.pc=0x1874#64) {w tree : Word} {node : ChainModel.Node} {d cap : Nat}
    (a : DispatchArgs s w tree node d cap) (range:d≤cap) (small:cap<2^64) :
    if cap=d then Steps keygenImage s 1 1 (b1874 s) ∧ (b1874 s).pc=0x1798#64
    else Steps keygenImage s 6 9 (enter s) ∧ Invariant (enter s) w tree node (cap-d) := by
  have branch : (b1874 s).pc=(if !(BitVec.ult (s.getReg .x5) (s.getReg .x25)) then 0x1798#64 else 0x1878#64):=rfl
  have tst : BitVec.ult (s.getReg .x5) (s.getReg .x25)=decide (d<cap):=by
    rw [a.digit,a.capAt]
    change decide ((_ : Word).toNat < (_ : Word).toNat)=_
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega : d<2^64)]
  rw [tst] at branch
  have first:=b1874_steps s pc (by trivial)
  by_cases eq:cap=d
  · rw [if_pos eq];exact ⟨first,by simpa [eq] using branch⟩
  · have lt : d<cap:=by omega
    rw [if_neg eq]
    have whereAt:(b1874 s).pc=0x1878#64:=by simpa [lt] using branch
    have steps:=first.trans (b1878_steps _ whereAt (by trivial))
    refine ⟨steps,⟨⟨a.stack,a.divisor,a.res,a.stride,a.nocapture,a.treeAt,a.zero4,a.zero5,a.zero7⟩,
      ?_,?_,a.header,a.nodeAt⟩⟩
    · rw [if_neg (by omega : ¬cap-d=0)];rfl
    · change s.getReg .x25-s.getReg .x5=_
      rw [a.capAt,a.digit,bv_ofNat_sub range small]

#print axioms dispatch
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev setup (s : MachineState) := b1864 (b183c (b182c s))
def queryHeader (s : MachineState) := s.getReg .x8+(s.getReg .x30 <<< 24)+(s.getReg .x5 <<< 32)

theorem setup_exec (s : MachineState) (p:s.pc=0x182c#64) (ss:s.getReg .x2=sp)
    (last:s.getReg .x31=sp+480#64) (noCapture:s.getReg .x19=0#64) :
    Steps keygenImage s 15 18 (setup s) ∧ (setup s).pc=0x1874#64 := by
  let a:=b182c s
  let b:=b183c a
  have as':a.getReg .x2=sp:=ss
  have al:a.getReg .x31=sp+480#64:=last
  have first:=b182c_steps s p (by trivial)
  have store:=b183c_steps a rfl (by simp [Result.obligs,b183cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,as',al,sp] <;> decide)
  refine ⟨(first.trans store).trans (b1864_steps b rfl (by trivial)),?_⟩
  have nc:(b182c s).getReg .x24=0#64:=by
    simp [b182c,b182cSym.res,Result.toState_getReg,E.eval,BinOp.eval,RegFile.get,noCapture]
  change (if (b182c s).getReg .x24==0#64 then _ else _)=_
  rw [nc];rfl

theorem setup_mem (s : MachineState) (ss:s.getReg .x2=sp) (last:s.getReg .x31=sp+480#64) :
   (setup s).getMem source=queryHeader s ∧ (setup s).getMem (source+8)=s.getReg .x14 ∧
   (setup s).getMem (source+32)=0#64 ∧ (setup s).getMem (source+40)=0#64 ∧
   (setup s).getMem (source+56)=0#64 := by
  simp [setup,b1864,b183c,b182c,b1864Sym.res,b183cSym.res,b182cSym.res,
    Result.toState_getMem,Result.toState_getReg,memEval,Addr.eval,E.eval,BinOp.eval,
    RegFile.get,ss,last,source,sp,queryHeader] <;>rfl

theorem setup_args (s : MachineState) (ss:s.getReg .x2=sp) (last:s.getReg .x31=sp+480#64)
    (noCapture:s.getReg .x19=0#64) (div:s.getReg .x21=36079#64) (res:s.getReg .x7=22193#64)
    (stride:s.getReg .x22=0x100000000#64) (d cap : Nat) (dig:s.getReg .x5=.ofNat 64 d)
    (limit:s.getReg .x25=.ofNat 64 cap) :
    DispatchArgs (setup s) (queryHeader s) (s.getReg .x14) (s.getReg .x10,s.getReg .x12,s.getReg .x11) d cap := by
  obtain ⟨header,tree,z4,z5,z7⟩:=setup_mem s ss last
  have nc:(b182c s).getReg .x24=0#64:=by
    simp [b182c,b182cSym.res,Result.toState_getReg,E.eval,BinOp.eval,RegFile.get,noCapture]
  exact ⟨⟨ss,div,res,stride,nc,tree,z4,z5,z7⟩,header,rfl,dig,limit⟩

#print axioms setup_exec
#print axioms setup_args
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
open ShrincsGolf OracleComp OracleSpec ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- The noncapturing machine keeps only the endpoint; the transcript still supplies
all logical path entries in the result used by the common tree program. -/
theorem chainProgram_canonical (l site lf ch n i v : Nat) (s : MachineState)
    (pr : Invariant s (ChainModel.header l lf ch i) (.ofNat 64 site) (ChainModel.nodeOf v) n) (hi : n<2^64) (bound : v<Logical.ChainSize) :
    SimRun keygenImage s (chainProgram l site lf ch n i v) (26*n) (fun t ans c=>
      Post s t (.ofNat 64 site) n (ChainModel.nodeOf ans.last) c ∧ ans.last<Logical.ChainSize) := by
  induction n generalizing i v s with
  | zero=>
    rw [chainProgram]
    apply (SimRun.of_steps_val (⟨v,[v]⟩ : ChainResult) (Steps.refl (image:=keygenImage) s)).conseq (by decide)
    rintro t val c ⟨rfl,rfl,rfl⟩ _
    exact ⟨⟨pr.pc,pr.nodeAt,pr.toFrame,RegsPreserved.refl _ _,fun _ _=>rfl,rfl⟩,bound⟩
  | succ n ih=>
    have hp : s.pc=0x1898#64:=by simpa using pr.pc
    have hash:=round_run s hp pr.stack pr.divisor pr.res pr.nocapture
    rw [invariant_query pr,ChainModel.logical_query] at hash
    let cont (ans : BitVec 256) := do
      let rest ← chainProgram l site lf ch n (i+1) (Logical.project 113 ans)
      pure (⟨rest.last,v::rest.path⟩ : ChainResult)
    have full:=hash.bind (m₂:=26*n) (ideal₂:=cont)
      (P₂:=fun t _ _ u val c=>Post t u (.ofNat 64 site) n (ChainModel.nodeOf val.last) c ∧ val.last<Logical.ChainSize) (fun t ans c h _=>by
        obtain ⟨rfl,rfl⟩:=h
        have step:=advance_invariant s ans pr hi
        rw [ChainModel.header_next,ChainModel.triple_node] at step
        have tail:=ih (i+1) (Logical.project 113 ans) (advance s ans) step (by omega) (Logical.project_lt 113 ans)
        have mapped:=tail.map (fun x : ChainResult=>(⟨x.last,v::x.path⟩ : ChainResult))
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ans c ⟨z,post,rfl⟩ _
        exact post)
    rw [chainProgram]
    apply full.conseq (by omega)
    rintro t ans c ⟨u,a,c1,c2,⟨rfl,rfl⟩,_,⟨⟨pc',result,frame,regs,mem,rfl⟩,inside⟩,_,rfl⟩ _
    refine ⟨?_,inside⟩
    refine ⟨pc',result,frame,fun r h=>(regs r h).trans (advance_registers s a r h),
      fun z hz=>(mem z hz).trans (advance_frame s a pr.stack z hz),?_⟩
    simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms chainProgram_canonical
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.SeedLoad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev addr (i : Nat) : Word := .ofNat 64 (0x220000+24*i)
abbrev choose (s : MachineState) := b1800 (b17e8 s)
abbrev caps (s : MachineState) := b1814 (choose s)
abbrev finish (s : MachineState) := b1828 (caps s)
def capAddr (s : MachineState) := s.getReg .x13+(s.getReg .x30 <<< 2)

theorem span (i : Fin 23552) (k : Fin 3) : accessValid (addr i+BitVec.ofNat 64 (8*k.val)) 8=true := by
  have sm:=i.isLt
  have sk:=k.isLt
  have a:(addr i+BitVec.ofNat 64 (8*k.val)).toNat=0x220000+24*i.val+8*k.val := by
    simp only [addr,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  simp [accessValid,rangeValid,a,MEMORY_BYTES];omega

private theorem scale (i : Fin 23552) : rv64_mulhu ((BitVec.ofNat 64 i.val) <<< 32) 0x1800000000#64+
    0x220000#64=addr i := by
  have sm:=i.isLt
  have si : ((BitVec.ofNat 64 i.val) <<< 32).toNat=i.val*2^32 := by
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i.val<2^64),Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  have scale : (rv64_mulhu ((BitVec.ofNat 64 i.val) <<< 32) 0x1800000000#64).toNat=24*i.val := by
    rw [PacketArith.mulhu_nat,si]
    change i.val*2^32*103079215104 / 2^64 = 24*i.val
    rw [show i.val*2^32*103079215104 = (24*i.val)*2^64 by omega]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,scale]
  change (24*i.val+2228224)%2^64=(2228224+24*i.val)%2^64
  rw [Nat.add_comm]

structure Source (s : MachineState) (i : Fin 23552) : Prop where
  privateMode : s.getReg .x17=0#64
  base : s.getReg .x18=0x220000#64
  stride : s.getReg .x9=0x1800000000#64
  selected : s.getReg .x29+s.getReg .x30=BitVec.ofNat 64 i.val
  cap : accessValid (capAddr s) 4=true

theorem fetch (s : MachineState) (pc:s.pc=0x17e8#64) (i : Fin 23552) (p : Source s i) :
    Steps keygenImage s 12 15 (finish s) ∧ (finish s).pc=0x182c#64 ∧ (finish s).getReg .x5=0#64 ∧
    (finish s).getReg .x25=(s.getWord32 (capAddr s)).zeroExtend 64 ∧
    ((finish s).getReg .x10,(finish s).getReg .x12,(finish s).getReg .x11)=
    (s.getMem (addr i),s.getMem (addr i+8),s.getMem (addr i+16)) ∧ (∀x,(finish s).getMem x=s.getMem x) := by
  have take : (b17e8 s).pc=0x1800#64:=by change (if s.getReg .x17==0#64 then _ else _)=_;rw [p.privateMode];rfl
  have front:=(b17e8_steps s pc (by trivial)).trans (b1800_steps _ take (by trivial))
  have ptr:(choose s).getReg .x11=addr i:=by
    change rv64_mulhu ((s.getReg .x29+s.getReg .x30) <<< 32) (s.getReg .x9)+s.getReg .x18=_
    rw [p.selected,p.stride,p.base,scale]
  have z0:accessValid (addr i) 8=true:=by simpa using span i 0
  have z1:accessValid (addr i+8#64) 8=true:=span i 1
  have z2:accessValid (addr i+16#64) 8=true:=span i 2
  have read:=b1814_steps (choose s) rfl (by simp [Result.obligs,b1814Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,z0,z1,z2])
  have ca:(caps s).getReg .x24=capAddr s:=rfl
  have limit:=b1828_steps (caps s) rfl (by rw [ca];simpa [signExtend12] using p.cap)
  refine ⟨(front.trans read).trans limit,rfl,rfl,?_,?_,fun _=>rfl⟩
  · change LoadKind.read (caps s) ((caps s).getReg .x24+signExtend12 0#12) .wu=_
    rw [ca,show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
    rfl
  · change ((choose s).getMem ((choose s).getReg .x11),(choose s).getMem ((choose s).getReg .x11+8#64),
      (choose s).getMem ((choose s).getReg .x11+16#64))=_
    rw [ptr]
    rfl

#print axioms fetch
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.SeedLoad
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Work (s : MachineState) (l lf tree ch : Nat) : Prop where
  stack : s.getReg .x2=Chain.sp
  last : s.getReg .x31=Chain.sp+480#64
  noCapture : s.getReg .x19=0#64
  radix : s.getReg .x21=36079#64
  factor : s.getReg .x7=22193#64
  stride : s.getReg .x22=0x100000000#64
  head : s.getReg .x8=.ofNat 64 (24+256*l+4096*lf)
  treeWord : s.getReg .x14=.ofNat 64 tree
  index : s.getReg .x30=.ofNat 64 ch

abbrev ready (s : MachineState) := enter (setup (SeedLoad.finish s))

private theorem first_header (l lf ch : Nat) :
    BitVec.ofNat 64 (24+256*l+4096*lf)+(BitVec.ofNat 64 ch <<< 24)+(0#64 <<< 32)=header l lf ch 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [header,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

/-- The signer and key generator read a fresh private chain start, then execute the complete chain.
The captured tree uses a different memory-writing chain path for its one selected leaf. -/
theorem chain_run (s : MachineState) (pc:s.pc=0x17e8#64) (i : Fin 23552)
    (l lf tree ch n v : Nat) (w : Work s l lf tree ch) (src : SeedLoad.Source s i)
    (cap : (s.getWord32 (SeedLoad.capAddr s)).zeroExtend 64=BitVec.ofNat 64 n)
    (positive : 0<n) (small : n<70) (bound : v<Logical.ChainSize)
    (value : (s.getMem (SeedLoad.addr i),s.getMem (SeedLoad.addr i+8),s.getMem (SeedLoad.addr i+16))=nodeOf v) :
    SimRun keygenImage s (chainProgram l tree lf ch n 0 v) (33+26*n) (fun t ans fee=>
      t.pc=0x1798#64 ∧ (t.getReg .x10,t.getReg .x12,t.getReg .x11)=nodeOf ans.last ∧
      ans.last<Logical.ChainSize ∧ Frame t (.ofNat 64 tree) ∧ RegsPreserved clobbered (ready s) t ∧
      (∀ a,Outside a→t.getMem a=(ready s).getMem a) ∧ fee=⟨33+26*n,42+167*n,n,n⟩) := by
  let u:=SeedLoad.finish s
  obtain ⟨fetch,atSetup,d0,c0,v0,_⟩:=SeedLoad.fetch s pc i src
  have capAt:u.getReg .x25=.ofNat 64 n:=c0.trans cap
  have vAt:(u.getReg .x10,u.getReg .x12,u.getReg .x11)=nodeOf v:=v0.trans value
  obtain ⟨init,atBranch⟩:=setup_exec u atSetup w.stack w.last w.noCapture
  have args:=setup_args u w.stack w.last w.noCapture w.radix w.factor w.stride 0 n d0 capAt
  have idx:u.getReg .x30=.ofNat 64 ch:=w.index
  have hd:u.getReg .x8=.ofNat 64 (24+256*l+4096*lf):=w.head
  have tr:u.getReg .x14=.ofNat 64 tree:=w.treeWord
  have headAt:queryHeader u=header l lf ch 0:=by rw [queryHeader,hd,idx,d0,first_header]
  rw [headAt,tr,vAt] at args
  have branch:=dispatch _ atBranch args (Nat.zero_le n) (by omega)
  rw [if_neg (by omega : n≠0)] at branch
  obtain ⟨prep,inv⟩:=branch
  rw [Nat.sub_zero] at inv
  have body:=chainProgram_canonical l tree lf ch n 0 v _ inv (by omega) bound
  apply (SimRun.steps_then ((fetch.trans init).trans prep) body).conseq (by omega)
  rintro t ans fee ⟨_,⟨⟨loc,node,fr,keep,mem,rfl⟩,size⟩,_,rfl⟩ _
  exact ⟨loc,node,size,fr,keep,mem,by simp [ExecCost.add]⟩

#check chain_run
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Frame (s : MachineState) (tree : Word) : Prop where
  stack : s.getReg .x2=sp
  divisor : s.getReg .x21=36079#64
  res : s.getReg .x7=22193#64
  stride : s.getReg .x22=0x100000000#64
  nocapture : s.getReg .x24=0#64
  treeAt : s.getMem (source+8)=tree
  zero4 : s.getMem (source+32)=0#64
  zero5 : s.getMem (source+40)=0#64
  zero7 : s.getMem (source+56)=0#64

structure Invariant (s : MachineState) (header tree : Word) (node : ChainModel.Node) (n : Nat) extends Frame s tree where
  pc : s.pc = if n=0 then 0x23c0#64 else 0x24c0#64
  count : s.getReg .x25=BitVec.ofNat 64 n
  headerAt : s.getMem source=header
  nodeAt : (s.getReg .x10,s.getReg .x12,s.getReg .x11)=node

theorem advance_invariant (s : MachineState) (a : BitVec 256) {w tree : Word} {d : ChainModel.Node} {n : Nat}
    (pr : Invariant s w tree d (n+1)) (hi : n+1<2^64) :
    Invariant (advance s a) (w+0x100000000#64) tree (Projection.triple 49 a) n := by
  have stable:=advance_registers s a
  have same (off : Nat) (ok : off=8 ∨ off=32 ∨ off=40 ∨ off=56) :
      (advance s a).getMem (source+BitVec.ofNat 64 off)=s.getMem (source+BitVec.ofNat 64 off) := by
    rcases ok with rfl|rfl|rfl|rfl <;> apply advance_untouched s a pr.stack <;> decide
  obtain ⟨decrement,branch⟩:=advance_count s a
  have e : s.getReg .x25-1=BitVec.ofNat 64 n := by
    rw [pr.count,show (1 : Word)=BitVec.ofNat 64 1 from rfl,bv_ofNat_sub (by omega) hi,Nat.add_sub_cancel]
  have z : BitVec.ofNat 64 n=0#64 ↔ n=0 := by
    constructor
    · intro h;have x:=congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n<2^64)] at x;exact x
    · rintro rfl;rfl
  refine ⟨⟨(stable .x2 (by decide)).trans pr.stack,(stable .x21 (by decide)).trans pr.divisor,
    (stable .x7 (by decide)).trans pr.res,(stable .x22 (by decide)).trans pr.stride,
    (stable .x24 (by decide)).trans pr.nocapture,
    (same 8 (by decide)).trans pr.treeAt,(same 32 (by decide)).trans pr.zero4,
    (same 40 (by decide)).trans pr.zero5,(same 56 (by decide)).trans pr.zero7⟩,
    ?_,decrement.trans e,?_,advance_node _ _ pr.stack pr.divisor pr.res pr.nocapture⟩
  · simpa only [e,z] using branch
  · rw [advance_header _ _ pr.stack pr.stride,pr.headerAt]

theorem invariant_query {s : MachineState} {w tree : Word} {d : ChainModel.Node} {n : Nat}
    (pr : Invariant s w tree d n) : q s=ChainModel.query w tree d := by
  rw [← pr.nodeAt]
  unfold q ChainModel.query
  rw [pr.headerAt,pr.treeAt,pr.zero4,pr.zero5,pr.zero7]
  rfl

def Outside (a : Word) : Prop := a.toNat<destination.toNat ∨ source.toNat+64≤a.toNat

def Post (s t : MachineState) (tree : Word) (n : Nat) (ans : ChainModel.Node) (cost : ExecCost) := 
    t.pc=0x23c0#64 ∧ (t.getReg .x10,t.getReg .x12,t.getReg .x11)=ans ∧
    Frame t tree ∧ RegsPreserved clobbered s t ∧ (∀ a,Outside a → t.getMem a=s.getMem a) ∧
    cost=⟨26*n,167*n,n,n⟩

theorem loop_run (n : Nat) (s : MachineState) (w tree : Word) (node : ChainModel.Node)
    (pr : Invariant s w tree node n) (hi : n<2^64) :
    SimRun signImage s (ChainModel.loop w tree node n) (26*n) (fun t ans c=>Post s t tree n ans c) := by
  induction n generalizing s w node with
  | zero =>
    rw [ChainModel.loop]
    apply (SimRun.of_steps_val node (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro t ans c ⟨rfl,rfl,rfl⟩ _
    exact ⟨pr.pc,pr.nodeAt,pr.toFrame,RegsPreserved.refl _ _,fun _ _=>rfl,rfl⟩
  | succ n ih =>
    have pc : s.pc=0x24c0#64:=by simpa using pr.pc
    have hash:=round_run s pc pr.stack pr.divisor pr.res pr.nocapture
    rw [invariant_query pr] at hash
    rw [ChainModel.loop]
    have full:=hash.bind (m₂:=26*n)
      (ideal₂:=fun ans=>ChainModel.loop (w+0x100000000#64) tree (Projection.triple 49 ans) n)
      (P₂:=fun t _ _ u ans c=>Post t u tree n ans c) (fun t ans c h _=>by
      obtain ⟨rfl,rfl⟩:=h
      exact ih (advance s ans) (w+0x100000000#64) (Projection.triple 49 ans)
        (advance_invariant s ans pr hi) (by omega))
    apply full.conseq (by omega)
    rintro t ans c ⟨u,a,c1,c2,⟨rfl,rfl⟩,_,⟨pc',result,frame,regs,mem,rfl⟩,_,rfl⟩ _
    refine ⟨pc',result,frame,fun r h=>(regs r h).trans (advance_registers s a r h),
      fun z hz=>(mem z hz).trans (advance_frame s a pr.stack z hz),?_⟩
    simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms loop_run
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure SavingFrame (s : MachineState) (tree : Word) : Prop where
  stack : s.getReg .x2=sp
  divisor : s.getReg .x21=36079#64
  res : s.getReg .x7=22193#64
  stride : s.getReg .x22=0x100000000#64
  enabled : s.getReg .x24≠0#64
  treeAt : s.getMem (source+8)=tree
  zero4 : s.getMem (source+32)=0#64
  zero5 : s.getMem (source+40)=0#64
  zero7 : s.getMem (source+56)=0#64

structure Saving (s : MachineState) (w tree : Word) (node : ChainModel.Node) (ch d n : Nat)
    extends SavingFrame s tree where
  pc : s.pc = if n=0 then 0x23c0#64 else 0x24c0#64
  count : s.getReg .x25=BitVec.ofNat 64 n
  headerAt : s.getMem source=w
  nodeAt : (s.getReg .x10,s.getReg .x12,s.getReg .x11)=node
  pointer : s.getReg .x26=tap ch d+16#64

theorem saving_query {s : MachineState} {w tree : Word} {d : ChainModel.Node} {ch i n : Nat}
    (pr : Saving s w tree d ch i n) : q s=ChainModel.query w tree d := by
  rw [←pr.nodeAt]
  unfold q ChainModel.query
  rw [pr.headerAt,pr.treeAt,pr.zero4,pr.zero5,pr.zero7]
  rfl

theorem saved_of_high {s : MachineState} {w tree : Word} {node : ChainModel.Node} {ch d n : Nat}
    (pr : Saving s w tree node ch d n) (a : BitVec 256) (hc : ch<23) (hd : d<70)
    (x : Word) (hx : sp.toNat≤x.toNat) :
    (savedAdvance s a).getMem x=(advance s a).getMem x := by
  have g:=tap_span ch d hc hd
  have g0 : (tap ch d).toNat<sp.toNat := by simpa using (g 0).2
  have g1 : (tap ch d+8).toNat<sp.toNat := (g 1).2
  have g2 : (tap ch d+16).toNat<sp.toNat := (g 2).2
  apply saved_outside s a ch d hc hd pr.pointer pr.enabled pr.stack pr.divisor pr.res
  all_goals intro he;rw [he] at hx;omega

private theorem static_round {w tree : Word} {node : ChainModel.Node} {ch d n : Nat}
    (s : MachineState) (a : BitVec 256) (pr : Saving s w tree node ch d (n+1)) (hc : ch<23) (hd : d<70) :
    SavingFrame (savedAdvance s a) tree := by
  have st (r : Reg) (hr : r∉clobbered) := (saved_regs s a r).trans (advance_registers s a r hr)
  have same (off : Nat) (ok : off=8 ∨ off=32 ∨ off=40 ∨ off=56) :
      (savedAdvance s a).getMem (source+BitVec.ofNat 64 off)=s.getMem (source+BitVec.ofNat 64 off) := by
    rcases ok with rfl|rfl|rfl|rfl
    all_goals rw [saved_of_high pr a hc hd _ (by decide)]
    all_goals apply advance_untouched s a pr.stack <;> decide
  exact ⟨(st .x2 (by decide)).trans pr.stack,(st .x21 (by decide)).trans pr.divisor,
    (st .x7 (by decide)).trans pr.res,(st .x22 (by decide)).trans pr.stride,
    fun eq=>pr.enabled ((st .x24 (by decide)).symm.trans eq),
    (same 8 (by decide)).trans pr.treeAt,(same 32 (by decide)).trans pr.zero4,
    (same 40 (by decide)).trans pr.zero5,(same 56 (by decide)).trans pr.zero7⟩

private theorem current_node (t : MachineState) :
   ((b24b4 (b251c t)).getReg .x10,(b24b4 (b251c t)).getReg .x12,(b24b4 (b251c t)).getReg .x11)=
   (t.getReg .x10,t.getReg .x12,t.getReg .x11) := rfl

private theorem head_next {w tree : Word} {node : ChainModel.Node} {ch d n : Nat}
    (s : MachineState) (a : BitVec 256) (pr : Saving s w tree node ch d (n+1)) (hc : ch<23) (hd : d<70) :
    (savedAdvance s a).getMem source=w+0x100000000#64 :=
  (saved_of_high pr a hc hd _ (by decide)).trans ((advance_header _ _ pr.stack pr.stride).trans
    (congrArg (·+0x100000000#64) pr.headerAt))

theorem saved_invariant {w tree : Word} {node : ChainModel.Node} {ch d n : Nat}
    (s : MachineState) (a : BitVec 256) (pr : Saving s w tree node ch d (n+1)) (hc : ch<23) (hd : d<70)
    (hi : n+1<2^64) :
    Saving (savedAdvance s a) (w+0x100000000#64) tree (Projection.triple 49 a) ch (d+1) n := by
  obtain ⟨decrement,branch⟩:=advance_count s a
  have e : s.getReg .x25-1=BitVec.ofNat 64 n := by
    rw [pr.count,show (1 : Word)=BitVec.ofNat 64 1 from rfl,bv_ofNat_sub (by omega) hi,Nat.add_sub_cancel]
  have z : BitVec.ofNat 64 n=0#64 ↔ n=0 := by
    constructor
    · intro h;have j:=congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n<2^64)] at j
      exact j
    · rintro rfl;rfl
  refine ⟨static_round s a pr hc hd, (saved_pc s a).trans ?_,(saved_regs s a .x25).trans (decrement.trans e),
    head_next s a pr hc hd,(current_node (post s a)).trans (raw_tail s a pr.stack pr.divisor pr.res).2.2,
    saved_pointer s a ch d pr.pointer⟩
  simpa only [e,z] using branch

#print axioms saved_invariant
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
end
