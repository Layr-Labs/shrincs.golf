import ShrincsGolfCandidate.Caps2833.Signer.CopyRegisters
import ShrincsGolfCandidate.Caps2833.Signer.RowWitness
import ShrincsGolfCandidate.Caps2833.Signer.AuthBase
import ShrincsGolfCandidate.Caps2833.Signer.AuthStack
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters LimbDivision
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev branch (s:MachineState):=b1bb4 (start s)
abbrev ingress (s:MachineState):=done (branch s)
abbrev clob:List Reg:=[.x1,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x27,.x28,.x30,.x31]
structure Constants (s:MachineState)(p:Logical.Position)(k:Fin 4)(child:Dig):Prop where
 stack:s.getReg .x2=sp
 layer:s.getReg .x20=W k.val
 flag:s.getMem (sp+24#64)=routeBits (route p)
 rows:s.getMem (sp+16#64)=address layerCount_offset
 salt:s.getMem (sp+120#64)=W (36+256*k.val)
 leaf:s.getReg .x18=W (leafId p k)
 tree:s.getReg .x9=W (treeId p k)
 msg:Message s child
 prj:s.getReg .x24=36079#64
 mul:s.getReg .x25=22193#64

theorem begin_run(s:MachineState)(p:Logical.Position)(k:Fin 4)(a:Nat)(child:Dig)(small:a<2^128)
    (pc:s.pc=0x1ba0#64)(adr:s.getReg .x13=bSlot (route p) k)(rom:rodata s)(ct:Constants s p k child)
    (x:s.getReg .x10=W a)(d:s.getReg .x11=W (params (route p) k.val).divisor)
    (q:s.getReg .x12=W (lastQ (params (route p) k.val).divisor a))(mask:s.getReg .x29=0xffffffff#64):
    let lo:=productLo (branch s)
    let hi:=productHi (branch s)
    Steps signImage s 30 45 (ingress s) ∧ Digest.LoopHead (ingress s) p k child lo hi 0 (fuel (route p) k) ∧
    RankArithmetic.value lo hi=a%(params (route p) k.val).divisor*(params (route p) k.val).words ∧
    RegsPreserved clob s (ingress s) ∧ (∀x,(ingress s).getMem x=s.getMem x) ∧
    (ingress s).getReg .x31=W (params (route p) k.val).block:=by
  let r:=route p
  let t:=start s
  obtain ⟨step1,pc1,b,lim,zero⟩:=scale s r k pc adr rom
  obtain ⟨step2,prod⟩:=read_count t r k a small pc1 ct.stack ct.layer ct.flag ct.rows rom x d q mask
  obtain ⟨step3,head,val⟩:=loop_head (branch s) p k a child prod ct.stack lim zero ct.salt ct.leaf ct.tree
    ⟨ct.msg.limb0,ct.msg.limb1,ct.msg.limb2,ct.msg.limb3⟩ ct.prj ct.mul
  refine ⟨(step1.trans step2).trans step3,head,val,?_,fun _=>rfl,b⟩
  intro q h;cases q <;>simp [clob] at h <;>rfl
#print axioms begin_run
end ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LeafSite
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes SignLeaf
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Visit (s t:MachineState) (seeds:StartFn) (r:Bool) (k:Fin 4) (j tree:Nat) (sel:Word) (out:LeafResult) (bill:ExecCost) : Prop where
  pc : t.pc=if j+1=leafCount r k.val then 0x1674#64 else 0x163c#64
  cursor : Roster t r k (j+1) tree sel
  material : Resident t seeds r k tree
  data : has t (Heap.leaf r k.val j) out.raw
  saved : sel=.ofNat 64 j → CopyDigit.Captured t (params (leafRoute r k.val j) k.val) out.paths
  mem(a:Word)(range:LeafHash.Outside a)(outside:sel=.ofNat 64 j → a.toNat<0x30000 ∨ 0x40000≤a.toNat)
     (miss:away (arena (Heap.leaf r k.val j)) a) : t.getMem a=s.getMem a
  time : bill.cycles≤1000032

theorem visit (s:MachineState) (pc:s.pc=0x163c#64) (seeds:StartFn) (r:Bool) (k:Fin 4) (j tree:Nat) (sel:Word)
    (hj:j<leafCount r k.val) (ro:Roster s r k j tree sel) (resident:Resident s seeds r k tree):
    SimRun signImage s (leafProgram seeds r k.val tree j) 51000 (fun t ans z=>Visit s t seeds r k j tree sel ans z) :=by
  let src:=called s k j
  obtain ⟨toLeaf,sent⟩:=enter s pc r k j tree sel hj ro
  have n:=leaf_limit r k
  let idx:Fin 2048:=⟨Heap.leaf r k.val j,heap_limit r k j hj⟩
  let i:Fin 1024:=⟨j,by omega⟩
  have data:=resident.keep (fun x _=>sent.mem x)
  have leaf:=LeafCall.dispatch src sent.pc seeds r k j tree sel sent.args (by omega) (data.len j hj) (data.pool j hj)
  have bound:∀(b:Bool)(l:Fin 4),(params b l.val).len≤23:=by decide +kernel
  have boot:opSteps k≤8:=by unfold opSteps;split <;>decide
  let ro₁:=sent.cursor
  apply ((SimRun.steps_then toLeaf leaf).then_steps_var (M:=8) (Q:=fun t v fee=>Visit s t seeds r k j tree sel v fee) ?_).conseq
    (by have b:=bound (leafRoute r k.val j) k;omega) (fun _ _ _ h _=> h)
  rintro t ans fee ⟨cost,⟨value,time⟩,_,rfl⟩ _
  have sidx:t.getReg .x18=arena idx:=(value.registers .x18 584 rfl).trans sent.dst
  have six:t.getReg .x21=.ofNat 64 j:=(value.registers .x21 560 rfl).trans ro₁.leaf
  have cnt:t.getReg .x24=.ofNat 64 (leafCount r k.val):=(value.registers .x24 536 rfl).trans ro₁.count
  have actual:=deposit t (value.back.trans (by rw [sent.ra];rfl)) idx i (leafCount r k.val) n ans.raw value.sp sidx six cnt value.raw
  obtain ⟨wr,after,nx,node,rest,regs⟩:=actual
  let u:=b161c t
  have mem(a:Word)(range:LeafHash.Outside a)(outside:sel=.ofNat 64 j → a.toNat<0x30000 ∨ 0x40000≤a.toNat)
      (miss:away (arena idx) a):u.getMem a=s.getMem a:=(rest a miss).trans ((value.mem a range outside).trans (sent.mem a))
  have reg(q:Reg)(o:Nat)(slot:LeafHash.slot q=some o)(no:q∉[Reg.x10,.x21]):u.getReg q=src.getReg q:=
      (regs q no).trans (value.registers q o slot)
  have stack':u.getReg .x2=sp:=(regs _ (by decide)).trans value.sp
  have b8:u.getMem (sp+8#64)=s.getMem (sp+8#64):=mem _ (by unfold LeafHash.Outside;decide) (fun _=>Or.inr (by decide)) (outside_node idx _ (by decide))
  have b16:u.getMem (sp+16#64)=s.getMem (sp+16#64):=mem _ (by unfold LeafHash.Outside;decide) (fun _=>Or.inr (by decide)) (outside_node idx _ (by decide))
  have keep: Resident u seeds r k tree:=resident.keep (fun x q=>mem x (quiet_leaf x q).1
      (fun _=>Or.inr (quiet_leaf x q).2) (outside_node idx x (le_trans (by decide) (quiet_leaf x q).2)))
  refine ⟨8,8,_,le_rfl,wr,after,⟨stack',(reg .x27 512 rfl (by decide)).trans ro₁.multiplier,(reg .x9 592 rfl (by decide)).trans ro₁.pool,
       (reg .x8 600 rfl (by decide)).trans ro₁.layer,nx,(reg .x19 576 rfl (by decide)).trans ro₁.treeId,
       (reg .x26 520 rfl (by decide)).trans ro₁.which,(regs _ (by decide)).trans cnt,
       (reg .x23 544 rfl (by decide)).trans ro₁.split,(reg .x25 528 rfl (by decide)).trans ro₁.high,
       (reg .x22 552 rfl (by decide)).trans ro₁.depth,(reg .x20 568 rfl (by decide)).trans ro₁.root,
       fun low=>b8.trans (ro.bias low),fun low=>b16.trans (ro.routeWord low)⟩,keep,node,?_,mem,?_⟩
  · intro hit
    apply Private.captured_keep (leafRoute r k.val j) k _ (value.recorded hit)
    intro ch d a
    have low:0x30000≤(Chain.location ch d a).toNat:=(Private.region_low (ch:=ch) (n:=70) le_rfl
      ⟨d.val,d.isLt,a,by rw [Nat.zero_add]⟩).1
    exact rest _ (outside_node idx _ low)
  · change opSteps k+15+cost.cycles+8≤1000032;omega

#print axioms visit
end ShrincsGolfCandidate.Caps2833.Signer.LeafSite
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LeafSite
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes SignLeaf
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem leaf_inj(r:Bool)(k:Fin 4)(a b:Nat)(va:a<leafCount r k.val)(vb:b<leafCount r k.val) :
    Heap.leaf r k.val a=Heap.leaf r k.val b → a=b:=by
  by_cases top:k.val=3
  · have av:a<318:=by simpa [leafCount,top] using va
    have bv:b<318:=by simpa [leafCount,top] using vb
    simp only [Heap.leaf,if_pos top]
    split <;>split <;>omega
  · simp [Heap.leaf,top]

theorem word_injective(a b:Fin 2048)(i m:Fin 3) (eq:arena a+BitVec.ofNat 64 (8*i.val)=arena b+BitVec.ofNat 64 (8*m.val)) :
    a.val=b.val:=by
  have num(j:Fin 2048)(k:Fin 3):(arena j+BitVec.ofNat 64 (8*k.val)).toNat=0x20000+24*j.val+8*k.val:=by
    simp only [arena,←BitVec.ofNat_add,BitVec.toNat_ofNat];exact Nat.mod_eq_of_lt (by have g:=j.isLt;have h:=k.isLt;omega)
  have e:=congrArg BitVec.toNat eq;rw [num,num] at e;have x:=i.isLt;have y:=m.isLt;omega

def side (s t:MachineState) (r:Bool) (k:Fin 4) (begin n:Nat) (sel:Word) :=∀(a:Word),
  LeafHash.Outside a →
  (∀j,begin≤j → j<begin+n → sel=.ofNat 64 j → a.toNat<0x30000 ∨ 0x40000≤a.toNat) →
  (∀j,begin≤j → j<begin+n → away (arena (Heap.leaf r k.val j)) a) → t.getMem a=s.getMem a

theorem previous {s t:MachineState}(r:Bool)(k:Fin 4)(i begin n:Nat)(sel:Word)(old:i<begin)(room:begin+n≤leafCount r k.val)
    (fr:side s t r k begin n sel)(v:Dig)(stored:has s (Heap.leaf r k.val i) v) :has t (Heap.leaf r k.val i) v:=by
  let dst:Fin 2048:=⟨Heap.leaf r k.val i,heap_limit _ _ _ (by omega)⟩
  have equal(b:Fin 3):t.getMem (arena dst+BitVec.ofNat 64 (8*b.val))=s.getMem (arena dst+BitVec.ofNat 64 (8*b.val)):=by
    let x:=arena dst+BitVec.ofNat 64 (8*b.val)
    have low:x.toNat<0x30000:=(span dst b).2
    apply fr _ (Or.inl (lt_trans low (by decide))) (fun _ _ _ _=>Or.inl low)
    intro j lj hj
    let other:Fin 2048:=⟨Heap.leaf r k.val j,heap_limit _ _ _ (by omega)⟩
    have no(m:Fin 3):x≠arena other+BitVec.ofNat 64 (8*m.val):=by
      intro e;have act:=word_injective dst other b m e
      have ex:=leaf_inj r k i j (by omega) (by omega) act;omega
    exact ⟨by simpa using no 0,no 1,no 2⟩
  have zero:t.getMem (arena dst)=s.getMem (arena dst):=by simpa using equal 0
  change (t.getMem (arena dst),t.getMem (arena dst+8#64),t.getMem (arena dst+16#64))=_
  rw [zero,show t.getMem (arena dst+8#64)=_ from equal 1,show t.getMem (arena dst+16#64)=_ from equal 2];exact stored

theorem path_before {s t:MachineState}(r:Bool)(k:Fin 4)(i begin n:Nat)(sel:Word)(old:i<begin)(room:begin+n≤leafCount r k.val)
    (fr:side s t r k begin n sel)(v:LeafResult)(this:sel=.ofNat 64 i)(st:CopyDigit.Captured s (params (leafRoute r k.val i) k.val) v.paths) :
    CopyDigit.Captured t (params (leafRoute r k.val i) k.val) v.paths:=by
  apply Private.captured_keep _ k _ st
  intro ch digit part
  let a:=Chain.location ch digit part
  have lo:0x30000≤a.toNat:=(Private.region_low (ch:=ch) (n:=70) le_rfl ⟨digit.val,digit.isLt,part,by rw [Nat.zero_add]⟩).1
  have hi:a.toNat<LeafHash.sp.toNat:=(Chain.tap_span ch.val digit.val ch.isLt digit.isLt part).2
  apply fr _ (Or.inl hi) _ (fun j lj hj=>outside_node ⟨Heap.leaf r k.val j,heap_limit _ _ _ (by omega)⟩ _ lo)
  intro j lb ub eq;have ex:=congrArg BitVec.toNat (this.symm.trans eq)
  have bound:=leaf_limit r k;simp only [BitVec.toNat_ofNat] at ex;omega

#check previous
#check path_before
end ShrincsGolfCandidate.Caps2833.Signer.LeafSite
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LeafSite
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes SignLeaf OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Leaves (s t:MachineState) (seeds:StartFn) (r:Bool) (k:Fin 4) (begin n tree:Nat) (sel:Word) (xs:List LeafResult) (bill:ExecCost) : Prop where
  pc : t.pc=0x1674#64
  cursor : Roster t r k (begin+n) tree sel
  material : Resident t seeds r k tree
  length : xs.length=n
  words(i:Nat)(hi:i<xs.length) : has t (Heap.leaf r k.val (begin+i)) xs[i].raw
  captured(i:Nat)(hi:i<xs.length)(chosen:sel=.ofNat 64 (begin+i)) : CopyDigit.Captured t (params (leafRoute r k.val (begin+i)) k.val) xs[i].paths
  mem : side s t r k begin n sel
  time : bill.cycles≤1000032*n

theorem batch_run (s:MachineState) (seeds:StartFn) (r:Bool) (k:Fin 4) (begin n tree:Nat) (sel:Word)
    (pc:s.pc=if n=0 then 0x1674#64 else 0x163c#64) (ro:Roster s r k begin tree sel) (resident:Resident s seeds r k tree)
    (count:begin+n=leafCount r k.val):
    SimRun signImage s (batch (leafProgram seeds r k.val tree) n begin) (51000*n)
      (fun t ans z=>Leaves s t seeds r k begin n tree sel ans z) :=by
  induction n generalizing s begin with
  | zero=>
    rw [batch]
    apply (SimRun.of_steps_val ([]:List LeafResult) (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro u xs z ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,by simpa only [Nat.add_zero] using ro,resident,rfl,fun _ h=>False.elim (by simpa using h),
        fun _ h _=>False.elim (by simpa using h),fun _ _ _ _=>rfl,le_rfl⟩
  | succ n ih=>
    have act:begin<leafCount r k.val:=by omega
    let cont(x:LeafResult):OracleComp HashSpec (List LeafResult):=do
      let xs ← batch (leafProgram seeds r k.val tree) n (begin+1)
      pure (x::xs)
    have one:=visit s (by simpa using pc) seeds r k begin tree sel act ro resident
    have chain:=one.bind (m₂:=51000*n) (ideal₂:=cont)
      (P₂:=fun t v _ u ys c=>∃tail,ys=v::tail ∧ Leaves t u seeds r k (begin+1) n tree sel tail c)
      (fun t v c post _=>by
        have restPC:t.pc=if n=0 then 0x1674#64 else 0x163c#64:=by
          rw [post.pc];by_cases done:n=0
          · rw [if_pos (by omega),if_pos done]
          · rw [if_neg (by omega),if_neg done]
        have rest:=ih t (begin+1) restPC post.cursor post.material (by omega)
        have mapped:=rest.map (v::·)
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (Nat.le_refl _)
        rintro u xs c ⟨tail,pass,rfl⟩ _;exact ⟨tail,rfl,pass⟩)
    rw [batch]
    apply chain.conseq (by omega)
    rintro u xs z ⟨t,v,c1,c2,head,_,⟨tail,rfl,rest⟩,_,rfl⟩ _
    have room:begin+1+n≤leafCount r k.val:=by omega
    have bound:begin<begin+1:=by omega
    have ix:begin+1+n=begin+(n+1):=by omega
    refine ⟨rest.pc,by simpa only [ix] using rest.cursor,rest.material,by simp [rest.length],?_,?_,?_,?_⟩
    · intro i hi;cases i with
      | zero=> simpa only [Nat.add_zero,List.getElem_cons_zero] using previous r k begin (begin+1) n sel bound room rest.mem v.raw head.data
      | succ i=>simpa only [show begin+1+i=begin+(i+1) by omega,List.getElem_cons_succ] using rest.words i (by simp at hi;omega)
    · intro i hi hit;cases i with
      | zero=>
        rw [Nat.add_zero] at hit
        simpa only [Nat.add_zero,List.getElem_cons_zero] using path_before r k begin (begin+1) n sel bound room rest.mem v hit (head.saved hit)
      | succ i=>
        have num:begin+1+i=begin+(i+1):=by omega
        simpa only [num,List.getElem_cons_succ] using rest.captured i (by simp at hi;omega) (by rwa [num])
    · intro a range out miss
      have tailEq:=rest.mem a range (fun j lo hi=>out j (by omega) (by omega)) (fun j lo hi=>miss j (by omega) (by omega))
      exact tailEq.trans (head.mem a range (out begin le_rfl (by omega)) (miss begin le_rfl (by omega)))
    · have a:=head.time;have b:=rest.time;change c1.cycles+c2.cycles≤1000032*(n+1);omega

#print axioms batch_run
end ShrincsGolfCandidate.Caps2833.Signer.LeafSite
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes SignLeaf
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev first(s:MachineState):=b16a8 (b1678 (b1674 s))

theorem prepare (s:MachineState) (p:s.pc=0x1674#64) (r:Bool) (k:Fin 4) (tree:Nat) (sel:Word)
    (ro:LeafSite.Roster s r k (leafCount r k.val) tree sel) :
    let t:=first s
    Steps signImage s 15 15 t ∧ t.pc=0x16b0#64 ∧ Mode t r k 0 tree ∧ (∀x,t.getMem x=s.getMem x) ∧
    t.getReg .x8=.ofNat 64 k.val ∧ t.getReg .x26=sel :=by
  let a:=b1674 s
  have cmp:∀(r:Bool)(k:Fin 4), (0#64).slt (BitVec.ofNat 64 (height r k.val))=true:=by decide +kernel
  have enter:a.pc=0x1678#64:=by
    simp only [a,b1674,b1674Sym.res,Result.toState_pc,CmpOp.eval,E.eval,ro.depth]
    cases r <;>fin_cases k <;>decide +kernel
  have steps:Steps signImage s 15 15 (first s):=
      ((b1674_steps s p (by trivial)).trans (b1678_steps a enter (by trivial))).trans (b16a8_steps _ rfl (by trivial))
  have top:(first s).getReg .x14=tag k.val (0+1) 0:=by
    change ((s.getReg .x8<<<32)>>>24)+0x1020#64=_
    rw [ro.layer];clear ro s p tree sel r cmp a enter steps;decide +revert +kernel
  exact ⟨steps,rfl,⟨⟨ro.stack,rfl,rfl,ro.treeId,ro.root,rfl,rfl⟩,by rw [Nat.sub_zero];exact (show (first s).getReg .x22=s.getReg .x22 from rfl).trans ro.depth,
     congrArg (· ^^^ 3#64) ro.layer,rfl,top,rfl,rfl⟩,fun _=>rfl,ro.layer,ro.which⟩

theorem words_loaded {s:MachineState} (r:Bool) (k:Fin 4) (xs:List LeafResult)
    (n:xs.length=leafCount r k.val) (v:∀j,(h:j<xs.length)→has s (Heap.leaf r k.val j) (xs[j]'h).raw) :
    Loaded s r k xs:=by
  intro j hj
  have inList:j<xs.length:=by rwa [n]
  simpa only [List.getElem?_eq_getElem inList,Option.getD_some] using v j inList

#print axioms prepare
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical
set_option autoImplicit false
theorem selected_canonical {s:MachineState}{z:Layer}{paths:List (List Nat)}(saved:Captured s z paths)(rank:Nat):
 ∀v∈selectedNodes z paths rank,v<ChainSize:=by
 intro v hv
 simp only [selectedNodes,List.mem_ofFn] at hv
 obtain ⟨j,rfl⟩:=hv
 have live:j.val<paths.length:=by rw [saved.length];exact j.isLt
 rw [List.getElem?_eq_getElem live,Option.bind_some]
 cases eq:paths[j.val][Logical.digits z rank j.val]? with
 | none=>exact (by decide : 0<ChainSize)
 | some v=>exact saved.canonical j v (List.mem_of_getElem? eq)
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes SignLeaf OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def grow (seeds:StartFn) (r:Bool) (k:Fin 4) (tree:Nat) : OracleComp HashSpec (List LeafResult × Rows) :=do
  let ls ← batch (leafProgram seeds r k.val tree) (leafCount r k.val) 0
  let rows ← rowsProgram r k.val tree ls (height r k.val)
  pure (ls,rows)

def untouched (a:Word) := LeafHash.Outside a ∧ scratchOutside a ∧
  (∀j:Fin 4,a≠rootBuffer+BitVec.ofNat 64 (8*j.val)) ∧ (a.toNat<0x20000 ∨ 0x40000≤a.toNat)

private theorem free_node (p:Fin 2048) (a:Word) (out:external a):LeafSite.away (arena p) a:=by
  have non (i:Fin 3):a≠arena p+BitVec.ofNat 64 (8*i.val):=by
    intro eq
    have hi:=(span p i).2
    have lo:0x20000≤(arena p+BitVec.ofNat 64 (8*i.val)).toNat:=by
      simp only [arena,←BitVec.ofNat_add,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by have a:=p.isLt;have b:=i.isLt;omega)];omega
    unfold external at out;rw [eq] at out;omega
  exact ⟨by simpa using non 0,non 1,non 2⟩

structure Grown (s t:MachineState) (r:Bool) (k:Fin 4) (tree:Nat) (sel:Word)
    (ans:List LeafResult × Rows) (bill:ExecCost):Prop where
  pc : t.pc=0x17e4#64
  stack : t.getReg .x2=0xdffd90#64
  layer : t.getReg .x8=.ofNat 64 k.val
  selected : t.getReg .x26=sel
  length : ans.1.length=leafCount r k.val
  result : rawAt t rootBuffer (ans.2 (height r k.val) 0)
  nodes : Ready t r k (height r k.val) ans.2
  saved (i:Nat)(hi:i<ans.1.length)(chosen:sel=.ofNat 64 i) : CopyDigit.Captured t (params (leafRoute r k.val i) k.val) ans.1[i].paths
  mem(a:Word)(out:untouched a) : t.getMem a=s.getMem a
  time : bill.cycles≤1100000000

theorem grow_run (s:MachineState) (seeds:StartFn) (r:Bool) (k:Fin 4) (tree:Nat) (sel:Word)
    (pc:s.pc=0x163c#64) (ro:LeafSite.Roster s r k 0 tree sel) (resident:LeafSite.Resident s seeds r k tree):
    SimRun signImage s (grow seeds r k tree) (51000*leafCount r k.val+15+65000*height r k.val)
      (fun t ans fee=>Grown s t r k tree sel ans fee):=by
  have pos:∀(b:Bool)(i:Fin 4),0<leafCount b i.val:=by decide +kernel
  have leaf:=LeafSite.batch_run s seeds r k 0 (leafCount r k.val) tree sel
    (by rw [if_neg (Nat.ne_of_gt (pos r k))];exact pc) ro resident (Nat.zero_add _)
  let cont (ls:List LeafResult) : OracleComp HashSpec (List LeafResult × Rows) := do
    let rows ← rowsProgram r k.val tree ls (height r k.val)
    pure (ls,rows)
  have both:=leaf.bind (m₂:=15+65000*height r k.val) (ideal₂:=cont)
    (P₂:=fun _ _ c t v z=>Grown s t r k tree sel v (c.add z))
    (fun t ls c leaves _=>by
      have cursor:LeafSite.Roster t r k (leafCount r k.val) tree sel:=by simpa only [Nat.zero_add] using leaves.cursor
      obtain ⟨step,start,mode,fr,level,which⟩:=prepare t leaves.pc r k tree sel cursor
      have loaded:Loaded (first t) r k ls:=by
        apply words_loaded r k ls leaves.length
        intro j hj
        have h:=leaves.words j hj
        unfold has at h ⊢
        rw [fr,fr,fr];simpa only [Nat.zero_add] using h
      have row:=execute (first t) start r k tree ls mode loaded (height r k.val) le_rfl
      have steps:=SimRun.steps_then step row
      have mapped:=steps.map (fun v=>(ls,v))
      rw [map_eq_bind_pure_comp] at mapped
      apply mapped.conseq (Nat.le_refl _)
      rintro u v cost ⟨rows,⟨rowfee,finish,_,rfl⟩,rfl⟩ _
      refine ⟨by simpa using finish.pc,finish.control.stack,
        finish.keepLayer.trans level,finish.keepSelected.trans which,leaves.length,finish.root rfl,finish.data,?_,?_,?_⟩
      · intro j hj hit
        have initial:=leaves.captured j hj (by simpa only [Nat.zero_add] using hit)
        simp only [Nat.zero_add] at initial
        apply Private.captured_keep (leafRoute r k.val j) k _ initial
        intro ch digit part
        let a:=Chain.location ch digit part
        have interval:0x30000≤a.toNat ∧ a.toNat<0x40000:=Private.region_low (ch:=ch) (n:=70) le_rfl
          ⟨digit.val,digit.isLt,part,by rw [Nat.zero_add]⟩
        have rb:∀v:Fin 4,a≠rootBuffer+BitVec.ofNat 64 (8*v.val):=by
          intro v e;have small:=interval.2;rw [e] at small;fin_cases v <;> contradiction
        exact (finish.mem a (Or.inl (lt_trans interval.2 (by decide))) rb (Or.inr interval.1)).trans (fr a)
      · intro a h
        obtain ⟨lf,sc,rb,other⟩:=h
        have ex:external a:=by unfold external;omega
        exact (finish.mem a sc rb ex).trans ((fr a).trans (leaves.mem a lf
          (by intros;omega) (fun j _ bound=>free_node ⟨Heap.leaf r k.val j,LeafSite.heap_limit r k j (by omega)⟩ a ex)))
      · have a:=leaves.time;have b:=finish.time;have z:=LeafSite.leaf_limit r k;have v:=(capacity r k).1
        change c.cycles+(15+rowfee.cycles)≤1100000000
        omega)
  apply both.conseq (by omega)
  rintro t v fee ⟨u,ls,a,b,_,_,ready,_,rfl⟩ _
  exact ready

#print axioms grow_run
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash.RowsArena
end
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes TreeHash.RowsArena
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
def authentication (p:Logical.Position) (k:Fin 4) (rows:Rows):List Nat:=
  siblings rows (params (route p) k.val).height (firstLevel p k) (pathIndex p k)

structure AuthPost (s t:MachineState) (p:Logical.Position) (k:Fin 4) (rows:Rows):Prop where
  pc : t.pc=0x1898#64
  stack : t.getReg .x2=0xdffd90#64
  values : material t (firstSlot (route p) k) (authentication p k rows)
  frame (x:Word)(free:¬touches (firstSlot (route p) k) (params (route p) k.val).height x):t.getMem x=s.getMem x

theorem auth_run (s:MachineState)(p:Logical.Position)(k:Fin 4)(rows:Rows)
    (pc:s.pc=0x17e4#64) (ss:s.getReg .x2=0xdffd90#64) (lv:s.getReg .x8=.ofNat 64 k.val)
    (sel:s.getReg .x26=.ofNat 64 (leafId p k)) (rt:s.getMem (0xdffd90#64+16#64)=if route p then 1#64 else 0#64)
    (bias:k.val≠3 → s.getMem (0xdffd90#64+8#64)=.ofNat 64 (2^height (route p) k.val))
    (ro:rodata s) (ready:Ready s (route p) k (height (route p) k.val) rows):
    ∃n c t,n≤210 ∧ c≤270 ∧ Steps signImage s n c t ∧ AuthPost s t p k rows:=by
  let r:=route p
  let h:=(params r k.val).height
  let index:=leaf r k.val (leafId p k)
  let begin:=firstSlot r k
  let heap:=flatten (height r k.val) rows
  have within:=selected_lf_lt p k
  let j:Fin 1024:=⟨leafId p k,lt_of_lt_of_le within (LeafSite.leaf_limit r k)⟩
  obtain ⟨pickN,u,pickBound,path,v⟩:=pick s r k j pc ss lv sel bias
  have rom:rodata u:=fun x a b=>(v.frame x).trans (ro x a b)
  have routeWord:u.getMem (0xdffd90#64+16#64)=if r then 1#64 else 0#64:=(v.frame _).trans rt
  obtain ⟨set,copyPC,regs,stack,fr⟩:=setup u r k index v.pc v.stack routeWord v.layer v.index rom
  let a:=authSetup u
  have mem(x:Word):a.getMem x=s.getMem x:=(fr x).trans (v.frame x)
  have cells:Ready a r k (height r k.val) rows:=fun d le j live=>TreeHash.Row.read_node mem _ _ (ready d le j live)
  obtain ⟨live,projected⟩:=selected_live_path p k rows cells
  have indexSize:index=2^h+pathIndex p k:=(origin p k).1
  have pi:pathIndex p k<2^h:=pathIndex_lt p k
  have w:2^h ≤ index ∧ index < 2^(h+1):=by rw [indexSize,pow_succ];omega
  obtain ⟨fit,hpos⟩:=room r k
  have aa:a.pc=(if h=0 then 0x1898#64 else 0x184c#64):=by rw [if_neg (Nat.ne_of_gt hpos)];exact copyPC
  obtain ⟨t,run,stop,_,keepsp,mat,rest⟩:=copy_stack a heap h index begin w (LeafSite.heap_limit _ _ _ within) fit aa regs live
  have hh:h≤10:=(by decide +kernel : ∀(b:Bool)(i:Fin 4),(params b i.val).height≤10) r k
  let mx:=material_path heap h index begin mat
  change fromHeap heap h index=authentication p k rows at projected
  rw [projected] at mx
  refine ⟨pickN+13+19*h,pickN+13+25*h,t,by omega,by omega,(path.trans set).trans run,?_,keepsp.trans (stack.trans v.stack),mx,?_⟩
  · exact stop
  · intro x outside;exact (rest x outside).trans (mem x)

#print axioms auth_run
end ShrincsGolfCandidate.Caps2833.Signer.Heap
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf OracleComp OracleSpec Logical TreeHash.RowsArena
set_option autoImplicit false
set_option maxHeartbeats 1300000
def output (p:Logical.Position) (k:Fin 4) (x:List LeafResult × Rows):TreeResult :=
  ⟨x.2 (height (route p) k.val) 0,Heap.authentication p k x.2,((x.1[leafId p k]?).getD default).paths⟩

theorem selected_route (p:Logical.Position)(k:Fin 4) : leafRoute (route p) k.val (leafId p k)=route p:=by
  by_cases top:k.val=3
  · have eq:k=3:=Fin.ext top
    subst k
    simp [leafRoute,leafId,F5Caps2833.Address.physical,route]
  · simp [leafRoute,top]

theorem chronological (sk:SecretKey)(p:Logical.Position)(k:Fin 4):
  treeProgram sk (route p) k.val (treeId p k) (some (leafId p k))=
    (do
      let tape ← batch (fun i=>ask (privateQuery sk 45 k.val (treeId p k) i)) (tapeLength (route p) k.val) 0
      let x ← grow (startsFrom tape) (route p) k (treeId p k)
      pure (output p k x)):=by
  have idx:(if k.val=3 ∧ route p=true then leafId p k-62 else leafId p k)=pathIndex p k:=by
    by_cases top:k.val=3
    · have h:k=3:=Fin.ext top
      subst k;simp [pathIndex,leafId,F5Caps2833.Address.physical]
    · simp [pathIndex,top]
  simp only [treeProgram,grow,bind_assoc,pure_bind,selected_first,output,Heap.authentication]
  simp only [show (if k.val=3 ∧ route p=true then 1 else 0)=firstLevel p k from rfl,idx,selected_depth]

#print axioms chronological
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
abbrev sp:Word:=0xdffd90
def slot : Reg → Option Nat
  | .x1 => some 216 | .x8 => some 208 | .x9 => some 200 | .x18 => some 192
  | .x19 => some 184 | .x20 => some 176 | .x21 => some 168 | .x22 => some 160
  | .x23 => some 152 | .x24 => some 144 | .x25 => some 136 | .x26 => some 128
  | .x27 => some 120 | _ => none
def safe (a:Word) := (a.toNat<0x160000 ∨ 0x162040≤a.toNat) ∧
  (a.toNat<0x220000 ∨ 0x2b0000≤a.toNat) ∧ (a.toNat<0xdff500 ∨ 0xdffe70≤a.toNat)

structure Input (s:MachineState) (sk:SecretKey) (p:Logical.Position) (k:Fin 4):Prop where
  pc : s.pc=0x1194#64
  sp : s.getReg .x2=0xdffe70#64
  root : s.getReg .x10=0xdffef8#64
  route : s.getReg .x11=if Logical.route p then 1#64 else 0#64
  layer : s.getReg .x12=.ofNat 64 k.val
  subtree : s.getReg .x13=.ofNat 64 (treeId p k)
  selected : s.getReg .x14=.ofNat 64 (leafId p k)
  secret : readBuffer s 0 32=sk
  rom : rodata s

structure Output (s t:MachineState) (p:Logical.Position) (k:Fin 4) (tape:List Dig) (fee:ExecCost):Prop where
  pc : t.pc=0x163c#64
  ready : LeafSite.Roster t (route p) k 0 (treeId p k) (.ofNat 64 (leafId p k))
  material : LeafSite.Resident t (startsFrom tape) (route p) k (treeId p k)
  routeWord : t.getMem (sp+16)=if route p then 1#64 else 0#64
  spills (q:Reg) (off:Nat) (stored:slot q=some off) : t.getMem (sp+BitVec.ofNat 64 off)=s.getReg q
  frame (x:Word) (hx:safe x) : t.getMem x=s.getMem x
  time : fee.cycles≤250000000

def Run := ∀(s:MachineState)(sk:SecretKey)(p:Logical.Position)(k:Fin 4), Input s sk p k →
  SimRun signImage s (batch (fun i=>ask (privateQuery sk 45 k.val (treeId p k) i)) (tapeLength (route p) k.val) 0)
     200000000 (Output s · p k · ·)

#check Run
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end
