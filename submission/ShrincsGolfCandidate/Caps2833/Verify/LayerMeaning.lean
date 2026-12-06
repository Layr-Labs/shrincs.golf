import ShrincsGolfCandidate.Caps2833.Verify.LeafEffect
import ShrincsGolfCandidate.Caps2833.Verify.HtOracle
import ShrincsGolfCandidate.Caps2833.Verify.LeafSlot
import ShrincsGolfCandidate.Caps2833.Verify.MergeResult
import ShrincsGolfCandidate.Caps2833.Verify.CarryDigest

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

def leafBudget (p:Position) (l:Fin 4):Nat:=
  let z:=params (route p) l.val
  1050+1001*z.len+167*(z.caps.sum-z.weight)+204*z.height

def accepted (p:Position) (l:Fin 4) (m:Wire.Material) (rank sibling:Nat):OracleComp HashSpec (Option Dig):=do
  let node←LeafVectorRun.oracle p l m rank
  some <$> HtOracle.climb l.val (treeId p l) (sibling::(layerNodes (route p) m l).outer) (firstLevel p l) (pathIndex p l) node

def parsed (p:Position) (l:Fin 4) (m:Wire.Material) (v:Nat):OracleComp HashSpec (Option Dig):=
  match picked p l m v with |none=>pure none | some (rank,sibling)=>accepted p l m rank sibling

theorem opening_eq (p:Position) (l:Fin 4) (m:Wire.Material) (child:Dig):
    HtOracle.opening p l child (layerNodes (route p) m l)=
    (qQuery (digestQuery l.val (leafId p l) (treeId p l) (layerNodes (route p) m l).counter child) >>=
      fun answer=>parsed p l m (project 112 answer)):=by
  unfold HtOracle.opening
  apply congrArg (fun k=>qQuery (digestQuery l.val (leafId p l) (treeId p l) (layerNodes (route p) m l).counter child) >>= k)
  funext answer
  cases eq:readRank (params (route p) l.val) (project 112 answer) with
  | none=>simp [eq,parsed,picked]
  | some pair=>
    rcases pair with ⟨carry,rank⟩
    by_cases large:MerkleSize≤(layerNodes (route p) m l).quotient*(params (route p) l.val).divisor+carry
    · simp [eq,large,parsed,picked]
    · simp only [eq,large,parsed,picked,if_false,accepted,LeafVectorRun.oracle,bind_assoc,map_eq_bind_pure_comp,Function.comp_def] <;>rfl

#print axioms opening_eq
end ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PathMath WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

theorem prepared (s:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (sibling:Nat) (raw:Dig)
    (env:Input s p l m sibling raw):
    let t:=ready s
    PathStep.Fixed t p l m sibling ∧ t.getReg .x13=0#64 ∧
       (t.getReg .x10,t.getReg .x11,t.getReg .x12)=splitNode (project 112 raw):=by
  let r:=route p;let a:=b1848 s;let b:=b1858 a;let t:=ready s
  have as':a.getReg .x2=sp:=env.stack
  have bs:b.getReg .x2=sp:=env.stack
  have st:t.getReg .x2=sp:=env.stack
  have ptr:b.getReg .x11=0xffc4d4#64+(if r then 16#64 else 0#64):=by
    simp only [b,b1858,b1858Sym.res,Result.toState_getReg,RegFile.get,BinOp.eval,E.eval,Addr.eval,as']
    rw [show a.getMem (sp+104#64)=_ from env.routeOffset]
    exact BitVec.add_comm _ _
  have level:b.getReg .x6=((if BitVec.ult 0#64 (finishedFlag l) then 1#64 else 0#64)+0xffffffffffffffff#64) &&&
       ((BinOp.w .sub).eval 9#64 (BitVec.ofNat 64 (params r l.val).height)):=by
    change (((if BitVec.ult 0#64 (a.getMem (a.getReg .x2+64#64)) then 1#64 else 0#64)+0xffffffffffffffff#64) &&&
      ((BinOp.w .sub).eval 9#64 (a.getReg .x24)))=_
    rw [as',show a.getMem (sp+64#64)=_ from env.atTop,show a.getReg .x24=_ from env.height]
  have first:(t.getReg .x19,t.getReg .x15,t.getReg .x16)=splitNode sibling:=by
    change (s.getReg .x19,s.getReg .x9 &&& s.getReg .x20,s.getReg .x9>>>48)=_
    rw [env.mask,halves,env.sibling]
  have hh:t.getReg .x17=.ofNat 64 (32+256*l.val):=by
    change b.getMem (b.getReg .x2+56#64)+32#64=_
    rw [bs, show b.getMem (sp+56#64)=_ from env.row]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (32#64).toNat=32 from rfl];omega
  refine ⟨⟨⟨st,?_,?_,rfl,env.scale,first,env.readonly,env.material⟩,⟨st,env.divisor,env.factor,env.mask⟩,
    env.leaf,?_,hh,env.parent,env.height⟩,rfl,?_⟩
  · change b.getReg .x11+b.getMem (b.getReg .x2+96#64)=_
    rw [ptr,bs,show b.getMem (sp+96#64)=_ from env.rowOffset,(index r l).1]
  · change s.getMem (s.getReg .x2+88#64)=_;rw [env.stack, env.nextBias]
  · change b.getReg .x6+1#64=_
    rw [level,(index r l).2];rfl
  · change (a.getMem (a.getReg .x2+120#64),b.getMem (b.getReg .x2+128#64),b.getMem (b.getReg .x2+136#64))=_
    rw [as',bs];exact env.node
#print axioms prepared
end ShrincsGolfCandidate.Caps2833.Verify.PathBegin
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathVector
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PathMath OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Result (s t:MachineState) (p:Position) (l:Fin 4) (raw:Dig) : Prop where
 rawAt:MergeCall.rawAt t raw
 node:(t.getReg .x10,t.getReg .x11,t.getReg .x12)=splitNode (project 112 raw)
 frame:PathFrame.Frame s t
 pc:t.pc=0x156c#64
 index:t.getReg .x13=.ofNat 64 (params (route p) l.val).height

private theorem eq_shr (i j:Nat):i/2^j/2=i/2^(j+1):=by rw [Nat.div_div_eq_div_mul,pow_succ]
private theorem nextpc (n j h:Nat) (size:j+(n+1)=h):
    (if h<j+2 then 0x156c#64 else 0x1934#64)=(if n=0 then 0x156c#64 else 0x1934#64):=by
  by_cases z:n=0 <;>simp [z,show h<j+2 ↔ n=0 by omega]

theorem loop (p:Position) (l:Fin 4) (m:Wire.Material) (first:Nat) (ok:Wire.Valid (route p) m)
    (small:first<2^128) (xs:List Nat) (s:MachineState) (j:Nat) (raw:Dig)
    (env:PathStep.Fixed s p l m first) (pc:s.pc=if xs.length=0 then 0x156c#64 else 0x1934#64)
    (size:j+xs.length=(params (route p) l.val).height)
    (data:∀i:Fin xs.length,xs[i.val]=PathFetch.sibling (route p) l m first (j+i.val))
    (ix:s.getReg .x13=.ofNat 64 j) (ch:(s.getReg .x10,s.getReg .x11,s.getReg .x12)=splitNode (project 112 raw))
    (atEnd:xs=[]→MergeCall.rawAt s raw):
    SimRun verifyImage s (HtOracle.climb l.val (treeId p l) xs (firstLevel p l+j) (pathIndex p l/2^j) raw)
      (60*xs.length) (fun t ans fee=>Result s t p l ans ∧ fee.cycles≤204*xs.length) :=by
  induction xs generalizing s j raw with
  | nil=>
    apply (SimRun.of_steps_val raw (Steps.refl (image:=verifyImage) s)).conseq (by decide)
    rintro t ans fee ⟨rfl,rfl,rfl⟩ _
    refine ⟨⟨atEnd rfl,ch,⟨fun _ _=>rfl,fun _ _=>rfl⟩,by simpa using pc,?_⟩,by decide⟩
    simpa only [List.length_nil,Nat.add_zero] using size ▸ ix
  | cons sib xs ih=>
    let z:=params (route p) l.val
    have length:z.height≤10:=by cases e:route p <;>fin_cases l <;>simp only [z,e] <;>decide +kernel
    have count:j+(xs.length+1)=z.height:=size
    let d:Fin 10:=⟨j,by omega⟩
    have branch:s.pc=0x1934#64:=by simpa using pc
    have actual:sib=PathFetch.sibling (route p) l m first j:=by simpa using data ⟨0,by simp⟩
    have one:=PathStep.run s p l m first d raw env branch ix ch (by change j<z.height;omega) small ok
    let child:=pathIndex p l/2^j
    let request:=if child%2=0 then mergeQuery l.val (firstLevel p l+j+1) (child/2) (treeId p l) (project 112 raw) sib
      else mergeQuery l.val (firstLevel p l+j+1) (child/2) (treeId p l) sib (project 112 raw)
    have qt:PathNode.query l.val (treeId p l) (firstLevel p l+1) d.val (pathIndex p l) (project 112 raw)
        (PathFetch.sibling (route p) l m first d.val)=request:=by
      unfold PathNode.query request;rw [←actual,show firstLevel p l+1+j=firstLevel p l+j+1 by omega]
    dsimp only at one
    rw [qt] at one
    have joint:=one.bind (m₂:=60*xs.length) (ideal₂:=fun ans=>HtOracle.climb l.val (treeId p l) xs
        (firstLevel p l+j+1) (child/2) ans)
      (P₂:=fun _ _ _ t ans fee=>Result s t p l ans ∧ fee.cycles≤204*xs.length)
      (fun t ans _ got _=>by
        obtain ⟨obs,node,written,inc,ex,_⟩:=got
        have tail:=ih t (j+1) ans (env.keep written) (ex.trans (nextpc _ _ _ count)) (by change j+1+xs.length=z.height;omega)
          (by intro i
              have hd:=data ⟨i.val+1,by simp⟩
              change xs[i.val]=PathFetch.sibling _ _ _ _ (j+(i.val+1)) at hd
              simpa [Nat.add_assoc,Nat.add_comm 1 i.val] using hd) inc node (fun _=>obs)
        rw [show firstLevel p l+(j+1)=firstLevel p l+j+1 by omega,←eq_shr] at tail
        apply tail.conseq le_rfl
        rintro u a c ⟨result,price⟩ _
        exact ⟨{result with frame:=written.trans result.frame},price⟩)
    change SimRun verifyImage s ((qQuery request)>>=fun ans=>HtOracle.climb l.val (treeId p l) xs
      (firstLevel p l+j+1) (child/2) ans) _ _
    apply joint.conseq (by simp [List.length_cons];omega)
    rintro t ans c ⟨_,_,a,b,firstDone,_,⟨result,price⟩,_,rfl⟩ _
    have head:=firstDone.2.2.2.2.2
    exact ⟨result,by change a.cycles+b.cycles≤204*(xs.length+1);omega⟩
#print axioms loop
end ShrincsGolfCandidate.Caps2833.Verify.PathVector
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathVector
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PathMath
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem run (s:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (first:Nat) (raw:Dig)
    (env:PathStep.Fixed s p l m first) (pc:s.pc=0x1934#64) (ix:s.getReg .x13=0#64)
    (ch:(s.getReg .x10,s.getReg .x11,s.getReg .x12)=splitNode (project 112 raw))
    (ok:Wire.Valid (route p) m) (small:first<2^128):
    let z:=params (route p) l.val
    SimRun verifyImage s (HtOracle.climb l.val (treeId p l) (first::(layerNodes (route p) m l).outer)
      (firstLevel p l) (pathIndex p l) raw) (60*z.height)
      (fun t ans fee=>Result s t p l ans ∧ fee.cycles≤204*z.height) :=by
  let r:=route p;let z:=params r l.val;let xs:=first::(layerNodes r m l).outer
  have pos:0<z.height:=(layerFacts r l).2.2.2.1
  have shape:xs.length=z.height:=by
    change 0<(params r l.val).height at pos
    simp only [xs,z,layerNodes,List.length_cons,List.length_ofFn];omega
  have data:∀i:Fin xs.length,xs[i.val]=PathFetch.sibling r l m first (0+i.val):=by
    rintro ⟨k,hk⟩
    change k<(layerNodes r m l).outer.length+1 at hk
    rw [Nat.zero_add]
    cases k with
    | zero=>rfl
    | succ k=>
      have inside:k<(layerNodes r m l).outer.length:=by omega
      change (layerNodes r m l).outer[k]=PathFetch.sibling r l m first (k+1)
      simp [PathFetch.sibling,List.getElem?_eq_getElem inside]
  have main:=loop p l m first ok small xs s 0 raw env (by rw [shape,if_neg (Nat.ne_of_gt pos)];exact pc)
    (by simpa only [Nat.zero_add] using shape) data ix ch (by simp [xs])
  simpa only [Nat.add_zero,pow_zero,Nat.div_one,shape] using main
#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.PathVector
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PathMath
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem run (s:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (sibling:Nat) (raw:Dig)
    (pc:s.pc=0x1848#64) (env:Input s p l m sibling raw)
    (ok:Wire.Valid (route p) m) (small:sibling<2^128):
    let z:=params (route p) l.val
    SimRun verifyImage s (HtOracle.climb l.val (treeId p l) (sibling::(layerNodes (route p) m l).outer)
      (firstLevel p l) (pathIndex p l) raw) (27+60*z.height)
      (fun t ans fee=>PathVector.Result (ready s) t p l ans ∧ fee.cycles≤27+204*z.height):=by
  let z:=params (route p) l.val
  have hn:s.getReg .x24≠0#64:=by
    rw [env.height];cases e:route p <;>fin_cases l <;>decide +kernel
  obtain ⟨step,branch,_⟩:=steps s pc env.stack hn
  obtain ⟨state,zero,node⟩:=prepared s p l m sibling raw env
  have trail:=PathVector.run (ready s) p l m sibling raw state branch zero node ok small
  apply (SimRun.steps_then step trail).conseq le_rfl
  rintro t ans fee ⟨sub,⟨obs,price⟩,_,rfl⟩ _
  exact ⟨obs,Nat.add_le_add_left price 27⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.PathBegin
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.RankLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
abbrev sp:Word:=MergeCall.sp

structure Result (s t:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (ans:Dig):Prop where
 pc:t.pc=0x1848#64
 stack:t.getReg .x2=sp
 node:(t.getMem LeafHash.result,t.getMem (LeafHash.result+8),t.getMem (LeafHash.result+16))=PathMath.splitNode (project 112 ans)
 regs:∀(k:Reg) (off:Nat),LeafHash.slot k=some off → k≠.x22 → t.getReg k=s.getReg k
 memory:∀q,AfterRank.free q→LeafHash.Outside q→t.getMem q=s.getMem q
 stored:t.getMem (sp+72#64)=s.getReg .x1 ∧ t.getMem (sp+80#64)=.ofNat 64 l.val

theorem run (s:MachineState) (pc:s.pc=0x17d4#64) (p:Position) (l:Fin 4) (m:Wire.Material) (rank:Nat)
    (env:AfterRank.Input s p l m rank) (inside:rank<(params (route p) l.val).words) (ok:Wire.Valid (route p) m):
    let z:=params (route p) l.val
    SimRun verifyImage s (LeafVectorRun.oracle p l m rank)
       (203+962*z.len+26*(z.caps.sum-z.weight))
       (fun t ans fee=>Result s t p l m ans ∧ fee.cycles≤1015+1001*z.len+167*(z.caps.sum-z.weight)):=by
  let z:=params (route p) l.val
  obtain ⟨n,c,u,nc,cc,ranked,pre⟩:=AfterRank.call s pc p l m rank env inside
  have leaf:=LeafEntry.run u pre.pc p l m rank pre.env pre.ro pre.material ok inside pre.digitsAt
  apply (SimRun.steps_then ranked leaf).conseq (by omega)
  rintro t ans fee ⟨sub,⟨done,price⟩,_,rfl⟩ _
  refine ⟨⟨done.pc,done.stack,done.node,fun k off h ne=>(done.saved k off h).trans (pre.saved k off h ne),
      fun q clean outside=>(done.mem q outside).trans (pre.memory q clean),
      (done.mem _ (by unfold LeafHash.Outside;decide)).trans pre.stored.1,
      (done.mem _ (by unfold LeafHash.Outside;decide)).trans pre.stored.2⟩,?_⟩
  change c+sub.cycles≤1015+1001*z.len+167*(z.caps.sum-z.weight)
  change sub.cycles≤907+62*z.len+167*(z.caps.sum-z.weight) at price
  change c≤108+939*z.len at cc
  omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.RankLeaf
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Branch (t:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (sibling:Nat) (leaf:Dig):Prop extends PathBegin.Input t p l m sibling leaf where
 fixed:LayerState.Static t p pk m
 left:t.getMem (sp+72#64)=.ofNat 64 (Geometry.rest p l-(params (route p) l.val).height)
 location:t.getReg .x23=.ofNat 64 (Geometry.word p l / 2^(params (route p) l.val).height)
 layer:t.getMem (sp+80#64)=.ofNat 64 l.val

private theorem limits (a:Word) (inside:LayerState.retained a) :
    AfterRank.free a ∧ LeafHash.Outside a:=by
  rcases inside with lo|hi|⟨i,rfl⟩
  · have ne (off:Word) (large:2^21≤(sp+off).toNat):a≠sp+off:=by intro ee;rw [ee] at lo;omega
    exact ⟨⟨⟨.inl (by change a.toNat<14679536;omega),.inl (by omega)⟩,ne _ (by decide),ne _ (by decide)⟩,
      .inl (by change a.toNat<14679056;omega)⟩
  · have ne (off:Word) (large:(sp+off).toNat<16337216):a≠sp+off:=by intro ee;rw [ee] at hi;omega
    exact ⟨⟨⟨.inr (by change 14679664≤a.toNat;omega),.inr (by omega)⟩,ne _ (by decide),ne _ (by decide)⟩,
      .inr ⟨by change 14679056+608≤a.toNat;omega,.inr (by change 14679784+24≤a.toNat;omega)⟩⟩
  · fin_cases i <;>unfold AfterRank.free RankCall.untouched LeafHash.Outside <;>decide +kernel

theorem leaf (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (rank sibling:Nat)
    (env:Ready s p l pk m rank sibling) (valid:Wire.Valid (route p) m):
    let z:=params (route p) l.val
    SimRun verifyImage s (LeafVectorRun.oracle p l m rank)
       (203+962*z.len+26*(z.caps.sum-z.weight))
       (fun t ans fee=>t.pc=0x1848#64 ∧ Branch t p l pk m sibling ans ∧ fee.cycles≤1015+1001*z.len+167*(z.caps.sum-z.weight)):=by
  have ain:AfterRank.Input s p l m rank:=⟨env.stack,env.layer,env.value,env.idx,env.slot 0,env.slot 6,env.stride,env.leaf,
    env.parent,env.ro,env.material⟩
  apply (RankLeaf.run s env.pc p l m rank ain env.fits valid).conseq le_rfl
  rintro t ans fee ⟨done,cost⟩ _
  have reg (k:Reg) (off:Nat) (sl:LeafHash.slot k=some off) (ne:k≠.x22):t.getReg k=s.getReg k:=done.regs k off sl ne
  have regs:LayerState.Regs s t:=by
    intro k hk
    cases k <;>simp at hk
    all_goals first|exact done.stack.trans env.stack.symm|exact reg _ _ rfl (by decide)
  have f:=env.toStatic.keep regs (fun a h=>done.memory a (limits a h).1 (limits a h).2)
  have twin:pairNat (t.getReg .x19) (t.getReg .x9)=sibling:=by rw [reg .x19 _ rfl (by decide),reg .x9 _ rfl (by decide),env.pair]
  have offsets (i:Fin 4) : let k:=([56,64,88,96]:List Nat)[i.val]'(by simpa using i.isLt)
    t.getMem (sp+.ofNat 64 k)=s.getMem (sp+.ofNat 64 k):=by
    fin_cases i <;>apply done.memory
    all_goals first|unfold AfterRank.free RankCall.untouched|unfold LeafHash.Outside
    all_goals decide +kernel
  refine ⟨done.pc,⟨⟨f.stack,(reg .x24 _ rfl (by decide)).trans env.height,(reg .x25 _ rfl (by decide)).trans env.path,
    (reg .x18 _ rfl (by decide)).trans env.parent,f.divisor,f.factor,f.mask,twin,done.node,(offsets 2).trans env.bias,
    (offsets 0).trans env.header,(offsets 1).trans env.flag,f.slot 6,(offsets 3).trans env.stride,f.slot 7,f.ro,f.material⟩,
    f,done.stored.1.trans env.left,(reg .x23 _ rfl (by decide)).trans env.location,done.stored.2⟩,cost⟩
#print axioms leaf
end ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

def Next (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (s:MachineState) (x:Dig):Prop:=
   if h:l.val<3 then LayerState.At s p ⟨l.val+1,by omega⟩ pk m x else HtReturn.Result pk s (some x)

private theorem free (q:Word) (h:LayerState.retained q):PathFrame.free q ∧ q≠sp+128#64 ∧ q≠sp+136#64:=by
  rcases h with lo|hi|⟨i,rfl⟩
  · have ne (off:Word) (large:2^21≤(sp+off).toNat):q≠sp+off:=by intro ee;rw [ee] at lo;omega
    exact ⟨.inl (by change q.toNat<14679664+168;omega),ne _ (by decide),ne _ (by decide)⟩
  · have ne (off:Word) (large:(sp+off).toNat<16337216):q≠sp+off:=by intro ee;rw [ee] at hi;omega
    exact ⟨.inr (by change 14679664+296≤q.toNat;omega),ne _ (by decide),ne _ (by decide)⟩
  · fin_cases i <;>unfold PathFrame.free <;> decide +kernel

private theorem bias_next : ∀ l j:Fin 4,j.val=l.val+1→PathLoad.counterBias l+0xffffffffffffffff#64=PathLoad.counterBias j:=by
  decide +kernel

theorem finish (s t:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (sib:Nat) (leaf ans:Dig)
    (env:Branch s p l pk m sib leaf) (done:PathVector.Result (PathBegin.ready s) t p l ans):
  Steps verifyImage t 8 8 (LayerNext.next t) ∧ Next p l pk m (LayerNext.next t) ans:=by
  let a:=PathBegin.ready s
  have ra:a.getReg .x1=s.getMem (sp+72#64):=by change s.getMem (s.getReg .x2+72#64)=_;rw [env.stack]
  have nextBias:a.getReg .x27=s.getMem (sp+88#64):=by change s.getMem (s.getReg .x2+88#64)=_;rw [env.stack]
  have same (q:Word):a.getMem q=s.getMem q:=rfl
  have regsA:LayerState.Regs s a:=by intro k hk;cases k <;>simp at hk <;>rfl
  have regsB:LayerState.Regs a t:=by intro k hk;apply done.frame.regs;cases k <;>simp [PathFrame.writes] at *
  have fixed:=env.fixed.keep (fun k hk=>(regsB _ hk).trans (regsA _ hk)) (fun q h=>(done.frame.mem q (free q h).1).trans (same q))
  have row:t.getMem (sp+80#64)=.ofNat 64 l.val:=(done.frame.mem _ (by unfold PathFrame.free;decide)).trans env.layer
  obtain ⟨steps,atPc,idx,table,bias,raw,stack,ram⟩:=LayerNext.run t done.pc fixed.stack l row ans done.rawAt
  have regsC:LayerState.Regs t (LayerNext.next t):=by intro k hk;cases k <;>simp at hk <;>rfl
  have last:=fixed.keep regsC (fun q h=>by rw [ram,if_neg (free q h).2.2,if_neg (free q h).2.1])
  refine ⟨steps,?_⟩
  unfold Next
  split
  · rename_i earlier
    let j:Fin 4:=⟨l.val+1,by omega⟩
    obtain ⟨pos,remain⟩:=Geometry.advance p l earlier
    have rr (k:Reg) (h:k∉PathFrame.writes):t.getReg k=a.getReg k:=done.frame.regs k h
    have rebias:PathLoad.counterBias l+0xffffffffffffffff#64=PathLoad.counterBias j:=bias_next l j rfl
    refine ⟨last,by rw [if_neg (by omega)] at atPc;exact atPc,idx,table,?_,?_,?_,?_,raw⟩
    · change t.getReg .x23=_;rw [rr .x23 (by decide),show a.getReg .x23=_ from env.location,pos]
    · change t.getReg .x1=_;rw [rr .x1 (by decide),ra,env.left,remain]
    · change t.getReg .x22=_;rw [rr .x22 (by decide)];rfl
    · rw [bias,rr .x27 (by decide),nextBias,env.nextBias,rebias]
  · rename_i endAt
    have terminal:l.val=3:=by have b:=l.isLt;omega
    exact last.last ans (by simpa only [terminal,if_true] using atPc) raw

theorem climb (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (sibling:Nat) (leaf:Dig)
    (pc:s.pc=0x1848#64) (env:Branch s p l pk m sibling leaf) (valid:Wire.Valid (route p) m) (small:sibling<MerkleSize):
    let z:=params (route p) l.val
    SimRun verifyImage s (HtOracle.climb l.val (treeId p l) (sibling::(layerNodes (route p) m l).outer)
      (firstLevel p l) (pathIndex p l) leaf) (35+60*z.height)
      (fun t ans fee=>Next p l pk m t ans ∧ fee.cycles≤35+204*z.height):=by
  have core:=PathBegin.run s p l m sibling leaf pc env.toInput valid (lt_trans small (by decide : MerkleSize<2^128))
  apply (core.then_steps_var (M:=8) (Q:=fun t ans fee=>Next p l pk m t ans ∧ fee.cycles≤35+204*(params (route p) l.val).height)
    (by intro t ans fee post _
        obtain ⟨exec,next⟩:=finish s t p l pk m sibling leaf ans env post.1
        exact ⟨8,8,_,by decide,exec,next,by have b:=post.2;change fee.cycles+8≤_;omega⟩)).conseq (by omega)
  exact fun _ _ _ a _=>a
#print axioms finish
#print axioms climb
end ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem accept (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (rank sibling:Nat)
    (env:Ready s p l pk m rank sibling) (valid:Wire.Valid (route p) m):
    SimRun verifyImage s (accepted p l m rank sibling) (leafBudget p l)
       (HtFold.Post (Next p l pk m) (leafBudget p l)):=by
  let z:=params (route p) l.val
  let R (t:MachineState) (v:Option Dig) (fee:ExecCost):=HtFold.Post (Next p l pk m) (35+204*z.height) t v fee
  have full:=(leaf s p l pk m rank sibling env valid).bind
    (m₂:=35+60*z.height)
    (ideal₂:=fun node=>some <$> HtOracle.climb l.val (treeId p l) (sibling::(layerNodes (route p) m l).outer)
          (firstLevel p l) (pathIndex p l) node)
    (P₂:=fun _ _ _=>R)
    (by intro t node _ obs _
        have c:=climb t p l pk m sibling node obs.1 obs.2.1 valid env.small
        apply (c.map some).conseq le_rfl
        rintro u _ fee ⟨ans,⟨done,cost⟩,rfl⟩ _
        exact ⟨done,cost⟩)
  apply full.conseq (by dsimp only [leafBudget,z];omega)
  rintro t result fee ⟨_,_,a,b,first,_,last,_,rfl⟩ _
  refine ⟨last.1,?_⟩
  have ca:=first.2.2
  have cb:=last.2
  change a.cycles+b.cycles≤_
  dsimp only [z,leafBudget] at cb ⊢
  omega
#print axioms accept
end ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem parseRun (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (raw:Wire.Raw)
    (v:Nat) (pc:s.pc=0x1684#64) (env:Before s p l pk m) (value:pairNat (s.getReg .x11) (s.getReg .x12)=v)
    (decoded:Wire.decode (route p) raw=some m):
    SimRun verifyImage s (parsed p l m v) (483+leafBudget p l)
       (HtFold.Post (Next p l pk m) (492+leafBudget p l)):=by
  obtain ⟨n,c,t,ns,cs,step,post⟩:=decideRank s pc p l pk m raw decoded v env value
  unfold parsed
  cases h:picked p l m v with
  | none=>
    rw [h] at post
    apply (SimRun.of_steps_val (none:Option Dig) step).conseq (by omega)
    rintro u r fee ⟨rfl,rfl,rfl⟩ _
    exact ⟨post,by change c≤_;omega⟩
  | some pair=>
    rcases pair with ⟨rank,sibling⟩
    rw [h] at post
    have accepted:=accept t p l pk m rank sibling post (Wire.valid_decode decoded)
    apply (SimRun.steps_then step accepted).conseq (by omega)
    rintro u r fee ⟨sub,⟨done,price⟩,_,rfl⟩ _
    exact ⟨done,by change c+sub.cycles≤_;omega⟩
#print axioms parseRun
end ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
end
