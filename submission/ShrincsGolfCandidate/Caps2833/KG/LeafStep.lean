import ShrincsGolfCandidate.Caps2833.KG.LeafStore
import ShrincsGolfCandidate.Caps2833.KG.LeafLive
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafReady
import ShrincsGolfCandidate.Caps2833.KG.ShortPacketRound
import ShrincsGolfCandidate.Caps2833.KG.Partition

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.LeafCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer Signer.KGLayer
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open LeafCallBlock
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

structure Finished (s t:MachineState) (tape:List Dig) (i:Nat) (out:LeafResult) (bill:ExecCost) : Prop where
  pc : t.pc=if i+1=318 then 0x1440#64 else 0x13dc#64
  cursor : Cursor t (i+1)
  saved : LeafLive.Saved t tape
  node : Heap.Write s t (Heap.leaf i) out.raw
  budget : bill.cycles≤1000028

theorem run (s:MachineState) (tape:List Dig) (i:Fin 318) (pc:s.pc=0x13dc#64) (c:Cursor s i.val)
    (saved:LeafLive.Saved s tape) :
    SimRun keygenImage s (leafProgram (startsFrom tape) false 3 0 i.val) 44000
      (fun t a fee=>Finished s t tape i.val a fee) :=by
  let a:=b140c (b13dc s)
  let r:=leafRoute false 3 i.val
  obtain ⟨toLeaf,now,fr,mem⟩:=enter s i pc c
  have savedA:LeafLive.Saved a tape:=LeafLive.keep saved (fun x _=>mem x) (fr .x19 (by decide)) (fr .x25 (by decide))
  have env:LeafCall.Arguments a r 3 i.val 0 unused:=by
    refine ⟨now.stack,now.result,?_,now.layer,now.leaf,now.tree,now.selected,now.capture⟩
    rw [now.shape]; unfold r leafRoute;by_cases deep:i.val<124 <;> simp [deep,show (124 ≤ i.val) ↔ ¬i.val<124 by omega]
  have small:=i.isLt
  have different: unused≠BitVec.ofNat 64 i.val:=by
    intro eq;have got:=congrArg BitVec.toNat eq;change 18446744073709551615=i.val%2^64 at got;omega
  have romAt:LeafPrologue.lenSlot r 3=TopData.ll r:=by cases r <;> rfl
  have actual:=LeafCall.run a now.pc (startsFrom tape) false 3 i.val 0 unused env (by omega) different
    (by change (a.getWord32 (LeafPrologue.lenSlot r 3)).toNat=(params r 3).len;rw [romAt];exact TopData.len _ savedA.caps r)
    (LeafMaterial.material _ tape savedA.pool savedA.caps i.val small)
  have joined:=SimRun.steps_then toLeaf actual
  have limit: (params r 3).len≤23:=by cases r <;> decide
  apply (joined.then_steps_var (M:=8) (Q:=fun t v fee=>Finished s t tape i.val v fee) ?_).conseq (by change 17+(107+1900*(params r 3).len)+8≤44000;omega) (fun _ _ _ h _=>h)
  rintro t out fee ⟨cost,⟨value,cycles⟩,_,rfl⟩ _
  have access (q:Reg) (o:Nat) (keep:LeafHash.slot q=some o) (other:q∉[.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x23]) :
      t.getReg q=s.getReg q:=(value.registers q o keep).trans (fr q other)
  have cur:Cursor t i.val:=⟨(access .x21 560 rfl (by decide)).trans c.index,(access .x22 552 rfl (by decide)).trans c.count,
    (access .x8 600 rfl (by decide)).trans c.stride,(access .x9 592 rfl (by decide)).trans c.pool,
    (access .x20 568 rfl (by decide)).trans c.layer,(access .x18 584 rfl (by decide)).trans c.tree,(access .x24 536 rfl (by decide)).trans c.skip,value.sp⟩
  have pos: t.getReg .x23=TreeNodes.arena (Heap.leaf i.val):=(value.registers .x23 544 rfl).trans now.dst
  obtain ⟨write,pcNext,curNext,node,other⟩:=store t i out.raw (value.back.trans (by rw [now.ra];rfl)) cur pos value.raw
  let u:=b1420 t
  have atIdx:Heap.leaf i.val<2048:=by have hm:=i.isLt;unfold Heap.leaf;split <;> omega
  have memSaved (x:Word) (hx:LeafLive.important x):u.getMem x=s.getMem x:=
    (other x (LeafLive.outside_store _ atIdx x hx)).trans ((value.mem x (LeafLive.outside_leaf x hx)).trans (mem x))
  have forest:Heap.Write s u (Heap.leaf i.val) out.raw:=⟨node.node,fun x hi h=>(node.other x hi h).trans ((value.mem x (Or.inl (lt_trans hi (by decide)))).trans (mem x))⟩
  refine ⟨8,8,u,le_rfl,write,pcNext,curNext,LeafLive.keep saved memSaved (access .x19 576 rfl (by decide)) (access .x25 528 rfl (by decide)),forest,?_⟩
  simp only [ExecCost.add];omega

#print axioms run
end ShrincsGolfCandidate.Caps2833.KG.LeafCaller
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.LeafCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer Signer.TreeNodes OracleSpec OracleComp
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 550000

/- Monadic composition follows the benchmark parent F5_2871.Machine.HtSignProof. -/
private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

private theorem SimRun.bind_pure {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : SimRun image s ideal m P) :
    SimRun image s (ideal >>= fun a => pure (f a)) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  simpa only [← map_eq_pure_bind] using h.map f

def cost (n : Nat) : ExecCost := ⟨18*n,(17+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩


structure BatchResult (s t:MachineState) (tape:List Dig) (first n:Nat) (ls:List LeafResult) (bill:ExecCost) : Prop where
  pc : t.pc=if first+n=318 then 0x1440#64 else 0x13dc#64
  cursor : Cursor t (first+n)
  saved : LeafLive.Saved t tape
  length : ls.length=n
  filled (j:Nat)(lo:j<n) : has t (Heap.leaf (first+j)) ((ls[j]?).getD default).raw
  previous (j:Nat)(prior:j<first)(v:Dig)(old:has s (Heap.leaf j) v) : has t (Heap.leaf j) v
  budget : bill.cycles≤1000028*n

private theorem slot_bound (j:Nat)(sj:j<318):Heap.leaf j<2048:=by unfold Heap.leaf;split <;>omega

theorem batch_run (s:MachineState) (tape:List Dig) (i n:Nat) (limit:i+n≤318)
    (pc:s.pc=if i=318 then 0x1440#64 else 0x13dc#64) (c:Cursor s i) (saved:LeafLive.Saved s tape) :
    SimRun keygenImage s (batch (leafProgram (startsFrom tape) false 3 0) n i) (44000*n)
      (fun t ls fee=>BatchResult s t tape i n ls fee) :=by
  induction n generalizing s i with
  | zero=>
    rw [batch]
    apply (SimRun.of_steps_val ([]:List LeafResult) (Steps.refl (image:=keygenImage) s)).conseq (by decide)
    rintro u a fee ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,c,saved,rfl,fun _ h=>False.elim (Nat.not_lt_zero _ h),fun _ _ _ h=>h,by decide⟩
  | succ n ih=>
    have h:i<318:=by omega
    let j:Fin 318:=⟨i,h⟩
    have one:=run s tape j (by simpa [show i≠318 by omega] using pc) c saved
    change SimRun keygenImage s (leafProgram (startsFrom tape) false 3 0 i >>= _) _ _
    rw [show 44000*(n+1)=44000+44000*n by omega]
    apply SimRun.bind_flat one
    rintro u leaf cost done _
    have more:=ih u (i+1) (by omega) done.pc done.cursor done.saved
    apply (SimRun.bind_pure (fun xs=>leaf::xs) more).conseq le_rfl
    rintro t _ fee ⟨xs,bulk,rfl⟩ _
    refine ⟨by simpa only [Nat.succ_add,Nat.add_succ] using bulk.pc,by simpa only [Nat.succ_add,Nat.add_succ] using bulk.cursor,
      bulk.saved,by simp [bulk.length],?_,?_,?_⟩
    · intro k inside
      cases k with
      | zero=> simpa using bulk.previous i (by omega) leaf.raw done.node.node
      | succ k=>
        simpa only [List.getElem?_cons_succ,show i+(k+1)=i+1+k by omega] using bulk.filled k (by omega)
    · intro k prev v existing
      have hk:k<318:=by omega
      exact bulk.previous k (by omega) v (done.node.keeps (slot_bound i h) (slot_bound k hk)
        (fun eq=>by have x: k=i:=(Heap.different_leaves hk h).mp eq;omega) existing)
    · have a:=done.budget;have b:=bulk.budget;simp only [ExecCost.add];omega

theorem all_leaves (s:MachineState) (tape:List Dig) (pc:s.pc=0x13dc#64) (cur:Cursor s 0) (saved:LeafLive.Saved s tape) :
    SimRun keygenImage s (batch (leafProgram (startsFrom tape) false 3 0) 318 0) (44000*318)
    (fun t ls z=>t.pc=0x1440#64 ∧ LeafLive.Saved t tape ∧ Cursor t 318 ∧ Heap.Loaded t ls ∧ z.cycles≤318008904) :=by
  apply (batch_run s tape 0 318 (by decide) pc cur saved).conseq le_rfl
  intro t ls z h _
  exact ⟨h.pc,h.saved,h.cursor,fun i hi=>by simpa using h.filled i hi,h.budget⟩

#print axioms all_leaves
end ShrincsGolfCandidate.Caps2833.KG.LeafCaller
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Tail296
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortState Cohorts CohortTransfer PacketContract LeafCallBlock
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
theorem advance (s:MachineState)(sk:SecretKey)(prior:List Dig)
 (pc:s.pc=0x1320#64)(core:State s sk)(d:CohortBoot.Short s 7)
 (full:PoolTranscript.Full s prior 13)(len:prior.length=3120) :
 SimRun keygenImage s (batch (fun k=>ask (privateQuery sk 45 3 0 k)) 150 3120) 3505040
 (fun t ans z=>t.pc=0x13dc#64 ∧ LeafCaller.Cursor t 0 ∧ LeafLive.Saved t (prior++ans) ∧ ans.length=150 ∧ z.cycles≤5100100):=by
  obtain ⟨head,ready,hr,hmem,level⟩:=HeaderTail296.form s sk pc core.stack core.tree core.key0 core.key1 d.shadow
  let a:=HeaderCode.b1350 (HeaderCode.b1320 s)
  have hm:∀x,Domain x→a.getMem x=s.getMem x:=by intro x h;apply hmem;rcases h with l|u|b <;> tauto
  have st:=keepCore core (fun r h=>hr r ((by decide : ∀r, r ∈ special → ¬ r ∈ [.x10,.x13,.x14,.x15,.x25]) r h))
      (fun x hx=>hm x (headerCore x hx))
  have done:=body a sk prior st (headerFull full hm) len ready
  have combined:=SimRun.steps_then head done
  apply (combined.then_steps_var (M:=5) (Q:=_) ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t ans fee ⟨cz,res,_,rfl⟩ _
  let u:=b13c8 t
  have step:=b13c8_steps t res.pc (by simp [Result.obligs,b13c8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,res.state.stack] <;> decide)
  have mem:∀x,u.getMem x=t.getMem x:=fun _=>rfl
  have sel:u.getReg .x24=0xffffffffffffffff#64:=by
    change t.getMem (t.getReg .x2+32#64)=_;rw [res.state.stack];exact res.state.select
  have pk:LeafLive.Saved u (prior++ans):=⟨PoolTranscript.completed (full_keep res.full (fun x _=>mem x)),
    (Caps.loaded sk).congr (fun x h=>(mem _).trans (res.state.rom x h)),res.state.link,res.state.outer,
    res.state.root,(res.preserved .x25 (by decide)).trans level⟩
  have cap:=res.budget
  refine ⟨5,5,u,le_rfl,step,rfl,⟨rfl,rfl,rfl,rfl,res.state.layer,res.state.tree,sel,res.state.stack⟩,
    pk,res.length,by change 18+cz.cycles+5≤5100100;omega⟩
#print axioms advance
end ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Tail296
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortState Cohorts
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def boundary (n:Nat) := if n=14 then 3270 else (cohort n).firstQuery
def stage (s:MachineState)(sk:SecretKey)(tape:List Dig)(n:Nat):Prop:=
  if n<6 then s.pc=(if n=5 then 0x11b4#64 else 0x1114#64) ∧ State s sk ∧ CohortBoot.Deep s n ∧ PoolTranscript.Full s tape n
  else if n<14 then s.pc=(if n=13 then 0x1320#64 else 0x127c#64) ∧ State s sk ∧ CohortBoot.Short s (n-6) ∧ PoolTranscript.Full s tape n
  else s.pc=0x13dc#64 ∧ LeafCaller.Cursor s 0 ∧ LeafLive.Saved s tape

theorem boundary_step : ∀j:Fin 14,boundary (j.val+1)=boundary j.val+queryCount j.val:=by decide +kernel

theorem advance (i:Fin 14)(s:MachineState)(sk:SecretKey)(prior:List Dig)
 (start:stage s sk prior i.val)(len:prior.length=boundary i.val) :
 SimRun keygenImage s (batch (fun k=>ask (privateQuery sk 45 3 0 k)) (queryCount i.val) (boundary i.val)) 3505040
 (fun t ans z=>stage t sk (prior++ans) (i.val+1) ∧ ans.length=queryCount i.val ∧ z.cycles≤5100100):=by
  fin_cases i
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Deep.advance (0:Fin 5) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Deep.advance (1:Fin 5) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Deep.advance (2:Fin 5) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Deep.advance (3:Fin 5) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Deep.advance (4:Fin 5) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Tail44.advance s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Short.advance (0:Fin 7) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Short.advance (1:Fin 7) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Short.advance (2:Fin 7) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Short.advance (3:Fin 7) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Short.advance (4:Fin 7) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Short.advance (5:Fin 7) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Short.advance (6:Fin 7) s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,h,d,f,l,z⟩ _;exact ⟨⟨p,h,d,f⟩,l,z⟩
  · obtain ⟨pc,core,shape,full⟩:=start
    apply (Tail296.advance s sk prior pc core shape full len).conseq le_rfl
    rintro u a c ⟨p,d,f,l,z⟩ _;exact ⟨⟨p,d,f⟩,l,z⟩
#print axioms advance
end ShrincsGolfCandidate.Caps2833.KG.CohortMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortState Cohorts
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/- Free-oracle composition follows the benchmark parent F5_2871.Machine.HtSignProof. -/
private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

private theorem SimRun.bind_pure {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : SimRun image s ideal m P) :
    SimRun image s (ideal >>= fun a => pure (f a)) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  simpa only [← map_eq_pure_bind] using h.map f

theorem groups (s:MachineState)(sk:SecretKey)(beginning:stage s sk [] 0)(n:Nat)(limit:n≤14) :
 SimRun keygenImage s (batch (fun k=>ask (privateQuery sk 45 3 0 k)) (boundary n) 0) (3505040*n)
 (fun t xs z=>stage t sk xs n ∧ xs.length=boundary n ∧ z.cycles≤5100100*n):=by
  induction n with
  | zero=>
    change SimRun keygenImage s (pure ([]:List Dig)) 0 _
    apply (SimRun.of_steps_val ([]:List Dig) (Steps.refl (image:=keygenImage) s)).conseq le_rfl
    rintro t xs fee ⟨rfl,rfl,rfl⟩ _;exact ⟨beginning,rfl,by decide⟩
  | succ n ih=>
    let i:Fin 14:=⟨n,by omega⟩
    have width:boundary (n+1)=boundary n+queryCount n:=boundary_step i
    rw [width,Partition.batch_append,show 3505040*(n+1)=3505040*n+3505040 by omega]
    apply SimRun.bind_flat (ih (by omega))
    rintro a prior c ⟨atN,len,oldBudget⟩ _
    have more:=advance i a sk prior atN len
    rw [Nat.zero_add]
    apply (SimRun.bind_pure (fun xs=>prior++xs) more).conseq le_rfl
    rintro t _ fee ⟨news,⟨out,lenNews,cap⟩,rfl⟩ _
    refine ⟨out,by rw [List.length_append,len,lenNews],?_⟩
    change c.cycles+fee.cycles≤5100100*(n+1);omega

theorem all_groups (sk:SecretKey) :
 SimRun keygenImage (Call.entered sk) (batch (fun k=>ask (privateQuery sk 45 3 0 k)) 3270 0) 50000000
  (fun t xs z=>t.pc=0x13dc#64 ∧ LeafCaller.Cursor t 0 ∧ LeafLive.Saved t xs ∧ z.cycles≤72000000):=by
  obtain ⟨boot,pc,core,deep⟩:=CohortBoot.entry sk
  have begun:stage (CohortBoot.path.res.toState (KeygenState.start sk)) sk [] 0:=⟨pc,core,deep,fun _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  apply (SimRun.steps_then boot (groups _ sk begun 14 (by decide))).conseq (by decide)
  rintro t a bill ⟨c,⟨result,_,cap⟩,_,rfl⟩ _
  obtain ⟨p,cur,live⟩:=result
  exact ⟨p,cur,live,by change 32+c.cycles≤72000000;omega⟩
#print axioms groups
#print axioms all_groups
end ShrincsGolfCandidate.Caps2833.KG.CohortMachine
end
