import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtFields
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtConfigBase
namespace ShrincsGolfCandidate.Sparse2928.SignHtResult
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxRecDepth 16500
set_option maxHeartbeats 1150000
def blocks(l:Fin 4):Nat:=(SignHtLeafRound.digitsCost l+6)*htN l+(htN l-1)
def calls(l:Fin 4):Nat:=(SignHtLeafRound.digitsCost l+1)*htN l+(htN l-1)
structure Returned (base t:MachineState) (h:Hash) (sk:SecretKey) (l:Fin 4) (tg:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71):Prop where
  pc:t.pc=0x2a20
  stack:t.getReg .x2=0xffdee0
  regs(i:Fin 13):t.getReg (SignHtReturn.tracked.getD i.val .x0)=base.getReg (SignHtReturn.tracked.getD i.val .x0)
  rootLo:t.getMem 0xffe0d8=(SignHtMeaning.row h sk l tree (htH l) 0).1
  rootHi:t.getMem 0xffe0e0=(SignHtMeaning.row h sk l tree (htH l) 0).2
  rootTop:t.getMem 0xffe0e8=0
  opened(d:Fin (htL l)):SignHtWalk.Stored t (SignHtEnds.resultSlot d) (PublicSign.chainOpen h sk l tree tg.val (fun j=>(ds j).val) d)
  sibling(j:Fin 10):j.val<htH l→SignHtWalk.Stored t (SignHtAuth.field l j) (Frames.asWide (SignHtMeaning.row h sk l tree j.val (SignHtAuth.sibling tg j)))
  frame(a:Word):keep l a→t.getMem a=base.getMem a

theorem run (h:Hash) (start:Nat) (base s:MachineState) (sk:SecretKey) (l:Fin 4) (tg:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71)
    (ti:tg.val<htN l) (good:∀ j,(ds j).val≤(SignHtEnds.length l).val) (ra:base.getReg .x1=0x2a20)
    (cfg:SignHtActivate.Initialized base s sk l tg tree ds):
    ∃ t k c,Trace Images.signImage (fun _=>h) start s k c (blocks l) (calls l) t ∧ k≤62000000 ∧ c≤267000000 ∧ Returned base t h sk l tg tree ds:=by
  let values:=SignHtMeaning.leaves h sk l tree
  let n:=start+(SignHtLeafRound.digitsCost l+1)*htN l
  obtain ⟨u,k,c,rows,bk,bc,out⟩:=SignHtLeaves.run (fun _=>h) start sk s l tg tree ds good cfg.cfg cfg.pc cfg.ctr cfg.index (htN l) (by rfl)
  have area (a:Word)(ha:a.toNat<0xff7960 ∨ 0xffde78≤a.toNat)(no:∀ j:Fin (htL l),nonlane a (SignHtEnds.resultSlot j)):=out.mem a (leafArea a ha) no
  obtain ⟨v,prep,lvl,f⟩:=SignHtLevels.beginTree u l tg tree (out.pc.trans (if_pos rfl))
    ((out.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.cfg.stack) ((out.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.cfg.buf) ((out.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.cfg.treeReg)
    out.count (merkleSaved out cfg.merkle)
  have initial:SignHtReduce.Nodes v (htN l) values:=fun j hj k=>(f _).trans (extendPlane h start sk l tg tree ds out j hj k)
  obtain ⟨w,parents,top,vs,auth⟩:=SignHtReduce.run (fun _=>h) n v l tg ti tree values lvl initial (htH l) (by rfl)
  have depth:SignHtReduce.offset l (htH l)=htN l-1:=(physical l).2.2.2.2
  have rootEq (d j:Nat):SignHtReduce.parentRow (fun _=>h) n l tree values d j=SignHtMeaning.row h sk l tree d j:=fixedRow h n l tree values d j
  have words(k:Fin 3):w.getMem (SignHtPairHash.lane 0 k.val)=SignHtPairHash.which (SignHtMeaning.row h sk l tree (htH l) 0) k:=
    (vs 0 (by unfold SignHtLevels.count;positivity) k).trans (congrArg (fun a=>SignHtPairHash.which a k) (rootEq _ _))
  have spill:SignHtReturn.Saved w base:=by
    intro i;let a:=SignHtReturn.spills.getD i.val 0
    have lo:=savedRange i
    have nr(slot:Fin 180):nonlane a slot:=before a lo.2 slot
    exact (auth.mem a (crownArea a (Or.inr lo.1)) (fun _ _=>nr _)).trans ((f a).trans ((area a (Or.inr lo.1) (fun _=>nr _)).trans (cfg.restore i)))
  obtain ⟨t,last,ret⟩:=SignHtReturn.run w base _ (top.pc.trans (if_pos rfl)) top.common.stack top.common.root ra spill words
  have all:=rows.trans ((Trace.ordinary prep parents).trans (Trace.ofSteps last))
  have siz:=physical l
  refine ⟨t,_,_,all.costs rfl rfl (by unfold blocks;omega) (by unfold calls;omega),by omega,by omega,
    ret.pc,ret.sp,ret.keep,ret.lo,ret.hi,ret.top,?_,?_,?_⟩
  · intro d k
    let slot:=SignHtEnds.resultSlot d
    have init:=out.opened d k
    rw [if_pos ti,SignHtMeaning.opening] at init
    exact (ret.frame _ (noRoot _ _)).trans ((auth.mem _ (SignHtReduce.sigSafe slot k) (fun j hj=>SignHtReduce.distinctLanes (auth_ne l d j hj) k)).trans ((f _).trans init))
  · intro j hj k
    have val:=auth.auth j hj k
    rw [rootEq] at val
    exact (ret.frame _ (noRoot _ _)).trans val
  · intro a ok
    have scope:a.toNat<0xff7960 ∨ 0xffde78≤a.toNat:=by have:=ok.1;unfold external at this;omega
    exact (ret.frame a ok.2.1).trans ((auth.mem a (crownArea a scope) ok.2.2.2).trans ((f a).trans ((area a scope ok.2.2.1).trans (cfg.mem a ok.1))))
end ShrincsGolfCandidate.Sparse2928.SignHtResult
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtResult.run
