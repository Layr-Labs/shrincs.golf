import ShrincsGolfCandidate.Caps2833.KG.LeafMaterial
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafState
import ShrincsGolfCandidate.Caps2833.KG.HeapState
import ShrincsGolfCandidate.Caps2833.KG.TreeBoot
import ShrincsGolfCandidate.Caps2833.KG.PacketCopy
import ShrincsGolfCandidate.Caps2833.PacketRaw
import ShrincsGolfCandidate.Caps2833.KG.Call
import ShrincsGolfCandidate.Caps2833.PacketKeygenCall
import ShrincsGolfCandidate.Caps2833.KG.ShortPacketRound

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.LeafLive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer Signer.KGLayer Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketContract
set_option autoImplicit false
set_option maxHeartbeats 320000

def important (x:Word) : Prop := (0x220000≤x.toNat ∧ x.toNat<0x250000) ∨ 0xfffc40≤x.toNat ∨ x=0xdfffc8#64 ∨ x=0xdffff8#64
structure Saved (s:MachineState) (tape:List Dig) : Prop where
  pool : LeafMaterial.PoolAt s tape
  caps : Caps.TopTable s
  returnPC : s.getMem 0xdfffc8#64=0x1038#64
  outerPC : s.getMem 0xdffff8#64=0x100c#64
  root : s.getReg .x19=0xdfffd8#64
  level : s.getReg .x25=768#64

theorem pool_word (j:Nat) (inside:j<6484) (k:Fin 3) : important (slot 0x220000#64 j k.val) :=by
  left
  have:=k.isLt
  have off : 24*j+8*k.val<2^64:=by omega
  have room : 0x220000+(24*j+8*k.val)<2^64:=by omega
  change _≤(0x220000#64+BitVec.ofNat 64 _).toNat ∧ _
  simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt off,show 0x220000%2^64=0x220000 by decide,Nat.mod_eq_of_lt room]
  omega

theorem outside_leaf (x:Word) (h:important x) : LeafHash.Outside x :=by
  rcases h with l|r|rfl|rfl
  · exact Or.inl (lt_trans l.2 (by decide))
  · exact Or.inr ⟨le_trans (by decide) r,Or.inr (le_trans (by decide) r)⟩
  · unfold LeafHash.Outside;decide
  · unfold LeafHash.Outside;decide

theorem outside_store (j:Nat) (bound:j<2048) (x:Word) (hx:important x) : Heap.free j x :=by
  have large:0x30000≤x.toNat:=by rcases hx with lo|hi|rfl|rfl <;> first | omega | decide
  intro k eq
  have low: (TreeNodes.arena j+BitVec.ofNat 64 (8*k.val)).toNat<0x30000:=(TreeNodes.span ⟨j,bound⟩ k).2
  rw [←eq] at low;omega

theorem keep {s t:MachineState} {tape:List Dig} (h:Saved s tape)
    (fr:∀x,important x→t.getMem x=s.getMem x)
    (r:t.getReg .x19=s.getReg .x19) (l:t.getReg .x25=s.getReg .x25) : Saved t tape :=
  ⟨fun j hj k=>(fr _ (pool_word j hj k)).trans (h.pool j hj k),h.caps.congr (fun _ hi=>fr _ (Or.inr (Or.inl hi))),
  (fr _ (Or.inr (Or.inr (Or.inl rfl)))).trans h.returnPC,(fr _ (Or.inr (Or.inr (Or.inr rfl)))).trans h.outerPC,r.trans h.root,l.trans h.level⟩

#print axioms keep
end ShrincsGolfCandidate.Caps2833.KG.LeafLive
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.PoolTranscript
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical PacketModel PacketContract Cohorts CohortTransfer
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

private theorem plane_eq (a b:Nat→Dig) (first n:Nat) (agree:∀i,first ≤ i→i<first+n→a i=b i) :
    plane a first n=plane b first n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [plane,plane,ih (fun _ lo hi=>agree _ lo (by omega)),agree (first+n) (by omega) (by omega)]

theorem node_eq (a b:Nat→Dig) (g j:Nat) (agree:∀i,i<physicalCount g→a i=b i) : node g a j=node g b j:=by
  unfold node
  rw [plane_eq a b 0 (lowWords g) (fun _ _ hi=>agree _ (by unfold physicalCount;omega)),
      plane_eq a b (lowWords g) (highWords g) (fun _ _ hi=>agree _ hi)]

def groupWord (tape:List Dig) (g j:Nat) : Nat :=
  node (cohort g).size (fun n=>tape[(cohort g).firstQuery+n]?.getD 0) j

def Full (s:MachineState) (tape:List Dig) (completed:Nat) : Prop :=
  ∀ i:Fin 14,i.val<completed→∀j,j<(cohort i.val).size→∀k:Fin 3,
    s.getMem (slot (dest i.val) j k.val)=field (groupWord tape i.val j) k.val

private theorem order : ∀u v:Fin 14,u.val<v.val →
  (cohort u.val).firstLabel+(cohort u.val).size≤(cohort v.val).firstLabel ∧
  (cohort u.val).firstQuery+queryCount u.val≤(cohort v.val).firstQuery :=by decide +kernel

private theorem positions : ∀i:Fin 14,(cohort i.val).firstLabel+(cohort i.val).size≤6484 ∧
    (dest i.val).toNat=0x220000+24*(cohort i.val).firstLabel:=by decide +kernel

private theorem bind_slot (u:Nat)(j k:Nat): slot (dest u) j k=slot 0x220000#64 ((cohort u).firstLabel+j) k :=by
  unfold slot dest
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 _ = BitVec.ofNat 64 0x220000+BitVec.ofNat 64 _
  rw [←BitVec.ofNat_add,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega

private theorem nat_slot (u:Fin 14)(j:Nat)(small:j<(cohort u.val).size)(k:Fin 3) :
    (slot (dest u.val) j k.val).toNat=0x220000+24*((cohort u.val).firstLabel+j)+8*k.val:=by
  have:=k.isLt;have hh:=(positions u).1
  simp only [slot,BitVec.toNat_add,(positions u).2,BitVec.toNat_ofNat];omega

/-- All previously expanded labels survive, including across the 44/296-label transitions. -/
theorem append_group {s t:MachineState} (prior news:List Dig) (i:Fin 14) (len:prior.length=(cohort i.val).firstQuery)
    (prepared:Full s prior i.val)
    (decoded:Result s t (group i) (dest i.val) 0xdffa80#64 (fun j=>news[j]?.getD 0)) :
    Full t (prior++news) (i.val+1) :=by
  intro u earlier j active k
  by_cases same:u=i
  · subst u;rw [decoded.nodes _ active k]
    apply congrArg (fun x=>field x k.val)
    apply node_eq
    intro q h
    rw [List.getElem?_append_right (by omega : prior.length≤(cohort i.val).firstQuery+q),
      show (cohort i.val).firstQuery+q-prior.length=q by omega]
  · have old:u.val < i.val:=by have d:u.val≠i.val:=fun e=>same (Fin.ext e);omega
    obtain ⟨le,qe⟩:=order u i old
    have oldword:=prepared u old j active k
    have kept:=decoded.unchanged (slot (dest u.val) j k.val)
      (Or.inl (by rw [nat_slot u j active k,(positions i).2];have:=k.isLt;omega))
      (Or.inl (by rw [nat_slot u j active k];have:=(positions u).1;have:=k.isLt;change _<0xdffa80;omega))
    rw [kept,oldword]
    apply congrArg (fun x=>field x k.val)
    apply node_eq
    intro q h
    change q<queryCount u.val at h
    rw [List.getElem?_append_left (by omega : (cohort u.val).firstQuery+q<prior.length)]

theorem completed {s:MachineState} {tape:List Dig} (done:Full s tape 14) : LeafMaterial.PoolAt s tape :=by
  intro j hj k
  let id:=if j<2560 then j/512 else if j<2604 then 5 else if j<6188 then 6+(j-2604)/512 else 13
  obtain ⟨ok,lo,hi,loc⟩:=packet_of j hj
  change (cohort id).firstLabel≤j at lo
  change j<(cohort id).firstLabel+(cohort id).size at hi
  let i:Fin 14:=⟨id,ok⟩
  have org:(cohort id).firstLabel+(j-(cohort id).firstLabel)=j:=by omega
  have read:=done i ok (j-(cohort id).firstLabel) (by change j-(cohort id).firstLabel<(cohort id).size;omega) k
  change s.getMem (slot (dest id) _ k.val)=field (groupWord tape id _) k.val at read
  rw [bind_slot,org] at read
  change s.getMem _=field (LeafMaterial.body tape j) k.val
  unfold LeafMaterial.body;rw [loc];exact read

#print axioms append_group
#print axioms completed
end ShrincsGolfCandidate.Caps2833.KG.PoolTranscript
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortState
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical PacketContract Cohorts CohortTransfer
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

/-- Persistently live input, the caller return chain and the selection word below
    the tree request. The private pool and saved header have separate lifetimes. -/
def core (x:Word) : Prop := x=0#64 ∨ x=8#64 ∨ x=0xdfff00#64 ∨ x=0xdfffc8#64 ∨ x=0xdffff8#64 ∨ 0xfffc40≤x.toNat
def external (x:Word) : Prop := core x ∨ x=0xdffef8#64 ∨ (0x220000≤x.toNat ∧ x.toNat<0x250000)

structure State (s:MachineState) (sk:SecretKey) : Prop where
  stack : s.getReg .x2=0xdffee0#64
  tree : s.getReg .x18=0#64
  root : s.getReg .x19=0xdfffd8#64
  layer : s.getReg .x20=3#64
  domain : s.getReg .x21=813#64
  key0 : s.getMem 0#64=sk.extractLsb' 0 64
  key1 : s.getMem 8#64=sk.extractLsb' 64 64
  select : s.getMem 0xdfff00#64=0xffffffffffffffff#64
  link : s.getMem 0xdfffc8#64=0x1038#64
  outer : s.getMem 0xdffff8#64=0x100c#64
  rom : ∀x:Word,0xfffc40≤x.toNat→s.getMem x=(KeygenState.start sk).getMem x

theorem State.keep {s t:MachineState}{sk:SecretKey} (p:State s sk) (reg:RegsPreserved callerSaved s t)
    (mem:∀x,core x→t.getMem x=s.getMem x) : State t sk:=
  ⟨(reg .x2 (by decide)).trans p.stack,(reg .x18 (by decide)).trans p.tree,(reg .x19 (by decide)).trans p.root,
    (reg .x20 (by decide)).trans p.layer,(reg .x21 (by decide)).trans p.domain,
    (mem _ (by unfold core;tauto)).trans p.key0,(mem _ (by unfold core;tauto)).trans p.key1,
    (mem _ (by unfold core;tauto)).trans p.select,(mem _ (by unfold core;tauto)).trans p.link,
    (mem _ (by unfold core;tauto)).trans p.outer,fun x a=>(mem _ (by unfold core;tauto)).trans (p.rom x a)⟩

theorem hash_away (x:Word) (hx:external x) (q:Nat) (small:q<258) : Round.Outside q x:=by
  have limits : x.toNat<16 ∨ x.toNat=0xdffef8 ∨ x.toNat=0xdfff00 ∨ 0xdfffc8≤x.toNat ∨ (0x220000≤x.toNat ∧ x.toNat<0x250000):=by
    rcases hx with (rfl|rfl|rfl|rfl|rfl|hi)|rfl|pool
    all_goals first | decide | omega
  refine ⟨?_,?_,?_⟩
  · intro h;rw [h] at limits;exact absurd limits (by decide)
  · intro i h
    have q0:∀k:Fin 4,0xdfff08≤(PacketCopy.dst+BitVec.ofNat 64 (8*k.val)).toNat ∧ (PacketCopy.dst+BitVec.ofNat 64 (8*k.val)).toNat≤0xdfff20:=by decide +kernel
    rw [h] at limits;have:=q0 i;omega
  · intro i h
    have:=i.isLt;rw [h,PacketFrame.cell_nat _ small _] at limits;omega

theorem fromBatch {site:GroupBatch.Site}{s t:MachineState}{sk:SecretKey}{o n:Nat}{xs:List Dig}{c:ExecCost}
    (small:n≤258) (done:GroupBatch.Finished site s sk o 0 n t xs c) :
    ∀ x,external x→t.getMem x=s.getMem x:=by
  intro x hx
  apply done.2.2.2.2.2 x
  intro j;apply hash_away _ hx;have:=j.isLt;omega

private theorem boxes:∀i:Fin 14,0x220000≤(dest i.val).toNat ∧ (dest i.val).toNat+24*group i≤0x250000:=by decide +kernel

theorem decoder_core (i:Fin 14)(x:Word)(h:core x ∨ x=0xdffef8#64) :
    away x (dest i.val).toNat (24*group i) ∧ away x 0xdffa80 1120:=by
  have l:=boxes i
  rcases h with (rfl|rfl|rfl|rfl|rfl|hi)|rfl
  all_goals unfold away;norm_num at * <;> omega

theorem afterDecode {s t:MachineState}{sk:SecretKey}{i:Fin 14}{xs:List Dig}(before:State s sk)
    (done:Result s t (group i) (dest i.val) 0xdffa80#64 (fun j=>xs[j]?.getD 0)) : State t sk:=
  before.keep done.regs (fun x hx=>done.unchanged _ (decoder_core i x (Or.inl hx)).1 (decoder_core i x (Or.inl hx)).2)

theorem full_keep {s t:MachineState}{xs:List Dig}{n:Nat} (old:PoolTranscript.Full s xs n)
    (mem:∀x,external x→t.getMem x=s.getMem x) : PoolTranscript.Full t xs n:=by
  intro i less j small k
  apply Eq.trans (mem _ (Or.inr (Or.inr ?_))) (old i less j small k)
  have terms:=boxes i;have right:k.val<3:=k.isLt
  have enough:(dest i.val).toNat+24*group i≤MEMORY_BYTES:=by change _≤16777216;omega
  rw [PacketStore.natural _ j (group i) small enough k]
  change j<group i at small
  omega

#print axioms afterDecode
#print axioms fromBatch
#print axioms full_keep
end ShrincsGolfCandidate.Caps2833.KG.CohortState
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KeygenBoot
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

shrincs_block path := pathRun {} literalImage 0x1114#64 33 0x1094#64 Call.bootPath.res.st

private def small (w : Addr×E) : Bool := w.1.base.isNone && decide (w.1.off.toNat<0xfffc40)
private theorem only_stack : path.res.st.mem.all small = true :=by decide +kernel

/-- Only the saved caller frame, tree frame and request scratch have been initialized:
every byte of the immutable keygen data segment still has its original value. -/
theorem rom (s : MachineState) (x : Word) (high : 0xfffc40≤x.toNat) :
    (path.res.toState s).getMem x=s.getMem x :=by
  apply Result.toState_getMem_frame
  intro w hw
  have sm:=List.all_eq_true.mp only_stack w hw
  rcases w with ⟨⟨b,off⟩,v⟩
  cases b with
  | none=>
    change (true && decide (off.toNat<0xfffc40))=true at sm
    have low : off.toNat<0xfffc40:=of_decide_eq_true sm
    change x≠off
    intro e;rw [e] at high;omega
  | some _=>contradiction


structure Deep (s:MachineState) (i:Nat) : Prop where
  counter : s.getReg .x24=.ofNat 64 i
  factor : s.getReg .x25=0x102000#64
  endPtr : s.getReg .x8=PacketCopy.cell 258
  inc : s.getReg .x26=4096#64
  stride : s.getReg .x22=24#64
  pool : s.getReg .x9=0x220000#64
  stop : s.getReg .x23=5#64
  top : s.getReg .x27=768#64

structure Short (s:MachineState) (i:Nat) : Prop where
  counter : s.getReg .x24=.ofNat 64 i
  factor : s.getReg .x25=0x102000#64
  endPtr : s.getReg .x8=PacketCopy.cell 258
  inc : s.getReg .x27=4096#64
  stride : s.getReg .x22=24#64
  pool : s.getReg .x23=0x22f420#64
  stop : s.getReg .x9=7#64
  first : s.getReg .x26=0x522000#64
  shadow : s.getMem 0xdffef8#64=768#64

theorem entry (sk:SecretKey) :
   let t:=path.res.toState (KeygenState.start sk)
   Steps keygenImage (Call.entered sk) 32 32 t ∧ t.pc=0x1114#64 ∧ CohortState.State t sk ∧ Deep t 0 :=by
  let s:=KeygenState.start sk
  obtain ⟨_,lo,hi⟩:=KeygenState.secret sk
  have run := (pathRun_sound {} literalImage 0x1114#64 s 33 0x1094#64 Call.bootPath.res.st path.res path (by simp [path.res])).1
  rw [literal_eq] at run
  exact ⟨run,rfl,⟨rfl,rfl,rfl,rfl,rfl,lo,hi,rfl,rfl,rfl,rom s⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

#print axioms entry
end ShrincsGolfCandidate.Caps2833.KG.CohortBoot
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortState Cohorts CohortTransfer PacketContract
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

abbrev Domain (x : Word) : Prop := x.toNat<0xdffef8 ∨ 0xdfff68≤x.toNat ∨ x=0xdfff00#64
theorem headerCore (x:Word) (hx:core x) : Domain x:=by
  rcases hx with rfl|rfl|rfl|rfl|rfl|hi
  all_goals first | decide | exact Or.inr (Or.inl (by omega))

theorem headerFull {s t:MachineState}{xs:List Dig}{i:Nat} (bound:PoolTranscript.Full s xs i)
    (fr:∀x,Domain x→t.getMem x=s.getMem x):PoolTranscript.Full t xs i:=by
  intro u sm j sj k
  have limits : ∀j:Fin 14,(dest j.val).toNat+24*group j≤0x250000:=by decide +kernel
  have l:=limits u
  change j<group u at sj
  apply Eq.trans (fr _ (Or.inl ?_)) (bound u sm j sj k)
  rw [PacketStore.natural _ j _ sj (by change _≤16777216;omega) k]
  have z:=k.isLt;omega

abbrev special : List Reg := [.x2,.x18,.x19,.x20,.x21]
def same (s t:MachineState) (regs:List Reg) : Prop:=∀r,r∈regs→t.getReg r=s.getReg r

theorem keepCore {s t:MachineState}{sk:SecretKey} (p:State s sk) (reg:same s t special) (mem:∀x,core x→t.getMem x=s.getMem x) : State t sk:=
  ⟨(reg .x2 (by decide)).trans p.stack,(reg .x18 (by decide)).trans p.tree,(reg .x19 (by decide)).trans p.root,
    (reg .x20 (by decide)).trans p.layer,(reg .x21 (by decide)).trans p.domain,
    (mem _ (by unfold core;tauto)).trans p.key0,(mem _ (by unfold core;tauto)).trans p.key1,
    (mem _ (by unfold core;tauto)).trans p.select,(mem _ (by unfold core;tauto)).trans p.link,
    (mem _ (by unfold core;tauto)).trans p.outer,fun x a=>(mem _ (by unfold core;tauto)).trans (p.rom x a)⟩

structure Done (s t:MachineState)(sk:SecretKey)(prior news:List Dig)(i:Fin 14)(ret:Word)(regs:List Reg)(fixed:List (Reg×Word))(fee:ExecCost) : Prop where
  pc:t.pc=ret
  state:State t sk
  full:PoolTranscript.Full t (prior++news) (i.val+1)
  preserved:same s t regs
  fresh:∀rw,rw∈fixed→t.getReg rw.1=rw.2
  shadow:t.getMem 0xdffef8#64=s.getMem 0xdffef8#64
  length:news.length=queryCount i.val
  budget:fee.cycles≤5100000

theorem execute (site:GroupBatch.Site)(i:Fin 14)(s:MachineState)(sk:SecretKey)(prior:List Dig)
    (state:State s sk)(full:PoolTranscript.Full s prior i.val)(len:prior.length=(cohort i.val).firstQuery)
    (ready:site.Ready s sk (cohort i.val).firstQuery 0) (size:site.size=queryCount i.val)
    (regs:List Reg)(fixed:List (Reg×Word))(safe:∀rw,rw∈fixed→¬rw.1∈callerSaved)(ret:Word)(even:ret &&& 0xfffffffffffffffe#64=ret)
    (pres:∀r, r ∈ (regs ++ special) → (¬ r ∈ site.regs) ∧ (¬ r ∈ callerSaved))
    (transfer:∀t,site.Ready t sk (cohort i.val).firstQuery (0+queryCount i.val)→RegsPreserved site.regs s t→
      ∃u n cy,Steps keygenImage t n cy u ∧ n≤6 ∧ cy≤9 ∧ u.pc=0x1990#64 ∧ u.getReg .x10=0x160000#64 ∧
        u.getReg .x11=.ofNat 64 (group i) ∧ u.getReg .x12=dest i.val ∧ u.getReg .x1=ret ∧ same t u (regs++special) ∧ (∀rw,rw∈fixed→u.getReg rw.1=rw.2) ∧ ∀ x,u.getMem x=t.getMem x) :
    SimRun keygenImage s (batch (fun j=>ask (privateQuery sk 45 3 0 j)) (queryCount i.val) (cohort i.val).firstQuery) 3505000
      (fun t ans fee=>Done s t sk prior ans i ret regs fixed fee) :=by
  let n:=queryCount i.val
  have sm:n≤258:=by change queryCount i.val≤258;rw [←size];exact site.bounded
  have batchRun:=GroupBatch.run site sk (cohort i.val).firstQuery 0 n (by rw [Nat.zero_add,size]) s ready
  have h:=batchRun.then_steps_var (M:=3500006) (Q:=fun t ans fee=>Done s t sk prior ans i ret regs fixed fee)
  apply (h ?_).conseq (by omega) (fun _ _ _ a _=>a)
  rintro t ans fee done _
  have mem:=fromBatch sm done
  have fres:same s t (regs++special):=fun r hr=>done.2.2.2.1 r (pres r hr).1
  obtain ⟨u,k,c,go,kn,cn,pc,raw,num,out,ra,fr,fresh,keep⟩:=transfer t done.1 done.2.2.2.1
  have regU:same s u (regs++special):=fun r hr=>(fr r hr).trans (fres r hr)
  have stU:=keepCore state (fun r hr=>regU r (List.mem_append_right _ hr)) (fun x hx=>(keep _).trans (mem x (Or.inl hx)))
  have fullU:=full_keep full (fun x hx=>(keep _).trans (mem x hx))
  have inputs:Passing u sk i ans:=⟨pc,raw,num,out,stU.stack,fun j x=>(keep _).trans (by simpa only [Nat.zero_add] using done.2.2.2.2.1 j x),stU.rom⟩
  obtain ⟨k',cy,v,run,sk',sc,res⟩:=CohortTransfer.run PacketKeygenCall.physical u sk i ans inputs
  have sep:=decoder_core i 0xdffef8#64 (Or.inr rfl)
  have cap:=done.2.1
  refine ⟨k+k',c+cy,v,by omega,go.trans run,?_,afterDecode stU res,PoolTranscript.append_group prior ans i len fullU res,?_,(fun rw hr=>(res.regs _ (safe rw hr)).trans (fresh rw hr)),
    (res.unchanged _ sep.1 sep.2).trans ((keep _).trans (mem _ (Or.inr (Or.inl rfl)))),done.2.2.1,?_⟩
  · rw [res.pc,ra,even]
  · intro r hr
    have hr':r∈regs++special:=List.mem_append_left _ hr
    exact (res.regs r (pres r hr').2).trans (regU r hr')
  · rw [cap];change (17+ORACLE_QUERY_RISCV_CYCLES)*n+(c+cy)≤5100000
    unfold ORACLE_QUERY_RISCV_CYCLES;omega
#print axioms execute
end ShrincsGolfCandidate.Caps2833.KG.CohortMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortState Cohorts CohortTransfer PacketContract
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev regs : List Reg := [.x22,.x23,.x24,.x25,.x26,.x27,.x8,.x9]
abbrev fixed : List (Reg×Word) := []
theorem body (j:Fin 5) (s:MachineState)(sk:SecretKey)(prior:List Dig)
    (state:State s sk)(full:PoolTranscript.Full s prior (j.val))(len:prior.length=258*j.val)
    (ready:DeepPacket.Ready s sk (258*j.val) 0)
    (offset:s.getReg .x13=.ofNat 64 (512*j.val))(stride:s.getReg .x22=24#64)(pool:s.getReg .x9=0x220000#64)
    : SimRun keygenImage s (batch (fun k=>ask (privateQuery sk 45 3 0 k)) 258 (258*j.val)) 3505000
       (fun t ans fee=>Done s t sk prior ans ⟨j.val,by have:=j.isLt;omega⟩ 0x11ac#64 regs fixed fee) :=by
  let i:Fin 14:=⟨j.val,by have:=j.isLt;omega⟩
  have values : (cohort i.val).firstQuery=258*j.val ∧ queryCount i.val=258 ∧ group i=512:=by
    dsimp only [i];fin_cases j <;> exact ⟨rfl,rfl,rfl⟩
  have keep : ∀r, r ∈ (regs ++ special) → (¬ r ∈ DeepPacket.site.regs) ∧ (¬ r ∈ callerSaved) :=by decide +kernel
  have runner:=CohortMachine.execute DeepPacket.site i s sk prior state full (values.1.symm ▸ len)
    (by change DeepPacket.Ready s sk _ _;rw [values.1];exact ready) (by rw [values.2.1];rfl)
    regs fixed (by decide +kernel) 0x11ac#64 (by decide) keep
  have stage:=runner (by
    intro t here saved
    have stop:=here.pc
    rw [values.2.1] at stop
    obtain ⟨step,pc,raw,num,out,ra,fr,mem⟩:=CohortTransfer.first t j stop
      ((saved .x13 (by decide)).trans offset) ((saved .x22 (by decide)).trans stride) ((saved .x9 (by decide)).trans pool)
    refine ⟨_,6,9,step,by decide,by decide,pc,raw,by rw [values.2.2];exact num,out,ra,?_,?_,mem⟩
    · intro r hr;exact fr r ((by decide +kernel : ∀r, r ∈ (regs++special) → ¬ r ∈[.x1,.x10,.x11,.x12]) r hr)
    · intro rw h;exact False.elim (List.not_mem_nil h))
  simpa only [values.1,values.2.1] using stage
#print axioms body
end ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Deep
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortState Cohorts CohortTransfer PacketContract
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
theorem advance (j:Fin 5)(s:MachineState)(sk:SecretKey)(prior:List Dig)
 (pc:s.pc=0x1114#64)(core:State s sk)(d:CohortBoot.Deep s j.val)
 (full:PoolTranscript.Full s prior (j.val))(len:prior.length=258*j.val) :
 SimRun keygenImage s (batch (fun k=>ask (privateQuery sk 45 3 0 k)) 258 (258*j.val)) 3505040
 (fun t ans z=>t.pc=(if j.val+1=5 then 0x11b4#64 else 0x1114#64) ∧ State t sk ∧ CohortBoot.Deep t (j.val+1) ∧
   PoolTranscript.Full t (prior++ans) ((j.val)+1) ∧ ans.length=258 ∧ z.cycles≤5100100):=by
  obtain ⟨head,ready,hr,hmem,start⟩:=HeaderDeep.form s sk pc core.stack core.tree core.key0 core.key1 j d.counter d.factor core.domain d.endPtr d.inc
  let a:=HeaderCode.b1144 (HeaderCode.b1114 s)
  have hm:∀x,Domain x→a.getMem x=s.getMem x:=by
    intro x h;apply hmem;rcases h with l|u|b <;> tauto
  have st:=keepCore core (fun r h=>hr r ((by decide : ∀r, r ∈ special → ¬ r ∈ [.x10,.x13,.x14,.x15]) r h))
      (fun x hx=>hm x (headerCore x hx))
  have done:=body j a sk prior st (headerFull full hm) len ready start ((hr .x22 (by decide)).trans d.stride) ((hr .x9 (by decide)).trans d.pool)
  have combined:=SimRun.steps_then head done
  apply (combined.then_steps_var (M:=2) (Q:=_) ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t ans fee ⟨cz,res,_,rfl⟩ _
  have prev: same s t regs:=fun r h=>(res.preserved r h).trans (hr r ((by decide : ∀r, r ∈ regs → ¬ r ∈ [.x10,.x13,.x14,.x15]) r h))
  obtain ⟨steps,atPc,idx,fr,keep⟩:=deepEdge t j res.pc ((prev .x24 (by decide)).trans d.counter) ((prev .x23 (by decide)).trans d.stop)
  have out:=keepCore res.state (fun r h=>fr r ((by decide : ∀r, r ∈ special → ¬ r ∈ [.x24]) r h)) (fun x _=>keep x)
  have outside:=full_keep res.full (fun x _=>keep x)
  have len2:=res.length
  have count:queryCount (j.val)=258:=by fin_cases j <;> rfl
  change ans.length=queryCount (j.val) at len2;rw [count] at len2
  have cap:=res.budget
  refine ⟨2,2,_,le_rfl,steps,atPc,out,⟨idx,((fr .x25 (by decide)).trans (prev .x25 (by decide))).trans d.factor,
    ((fr .x8 (by decide)).trans (prev .x8 (by decide))).trans d.endPtr,
    ((fr .x26 (by decide)).trans (prev .x26 (by decide))).trans d.inc,
    ((fr .x22 (by decide)).trans (prev .x22 (by decide))).trans d.stride,
    ((fr .x9 (by decide)).trans (prev .x9 (by decide))).trans d.pool,
    ((fr .x23 (by decide)).trans (prev .x23 (by decide))).trans d.stop,
    ((fr .x27 (by decide)).trans (prev .x27 (by decide))).trans d.top⟩,outside,len2,by change 17+cz.cycles+2≤5100100;omega⟩
#print axioms advance
end ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Deep
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Short
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortState Cohorts CohortTransfer PacketContract
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev regs : List Reg := [.x22,.x23,.x24,.x25,.x26,.x27,.x8,.x9]
abbrev fixed : List (Reg×Word) := []
theorem body (j:Fin 7) (s:MachineState)(sk:SecretKey)(prior:List Dig)
    (state:State s sk)(full:PoolTranscript.Full s prior (6+j.val))(len:prior.length=1314+258*j.val)
    (ready:ShortPacket.Ready s sk (1314+258*j.val) 0)
    (offset:s.getReg .x13=.ofNat 64 (512*j.val))(stride:s.getReg .x22=24#64)(pool:s.getReg .x23=0x22f420#64)
    : SimRun keygenImage s (batch (fun k=>ask (privateQuery sk 45 3 0 k)) 258 (1314+258*j.val)) 3505000
       (fun t ans fee=>Done s t sk prior ans ⟨6+j.val,by have:=j.isLt;omega⟩ 0x1318#64 regs fixed fee) :=by
  let i:Fin 14:=⟨6+j.val,by have:=j.isLt;omega⟩
  have values : (cohort i.val).firstQuery=1314+258*j.val ∧ queryCount i.val=258 ∧ group i=512:=by
    dsimp only [i];fin_cases j <;> exact ⟨rfl,rfl,rfl⟩
  have keep : ∀r, r ∈ (regs ++ special) → (¬ r ∈ ShortPacket.site.regs) ∧ (¬ r ∈ callerSaved) :=by decide +kernel
  have runner:=CohortMachine.execute ShortPacket.site i s sk prior state full (values.1.symm ▸ len)
    (by change ShortPacket.Ready s sk _ _;rw [values.1];exact ready) (by rw [values.2.1];rfl)
    regs fixed (by decide +kernel) 0x1318#64 (by decide) keep
  have stage:=runner (by
    intro t here saved
    have stop:=here.pc
    rw [values.2.1] at stop
    obtain ⟨step,pc,raw,num,out,ra,fr,mem⟩:=CohortTransfer.second t j stop
      ((saved .x13 (by decide)).trans offset) ((saved .x22 (by decide)).trans stride) ((saved .x23 (by decide)).trans pool)
    refine ⟨_,6,9,step,by decide,by decide,pc,raw,by rw [values.2.2];exact num,out,ra,?_,?_,mem⟩
    · intro r hr;exact fr r ((by decide +kernel : ∀r, r ∈ (regs++special) → ¬ r ∈[.x1,.x10,.x11,.x12]) r hr)
    · intro rw h;exact False.elim (List.not_mem_nil h))
  simpa only [values.1,values.2.1] using stage
#print axioms body
end ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Short
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Short
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortState Cohorts CohortTransfer PacketContract
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
theorem advance (j:Fin 7)(s:MachineState)(sk:SecretKey)(prior:List Dig)
 (pc:s.pc=0x127c#64)(core:State s sk)(d:CohortBoot.Short s j.val)
 (full:PoolTranscript.Full s prior (6+j.val))(len:prior.length=1314+258*j.val) :
 SimRun keygenImage s (batch (fun k=>ask (privateQuery sk 45 3 0 k)) 258 (1314+258*j.val)) 3505040
 (fun t ans z=>t.pc=(if j.val+1=7 then 0x1320#64 else 0x127c#64) ∧ State t sk ∧ CohortBoot.Short t (j.val+1) ∧
   PoolTranscript.Full t (prior++ans) ((6+j.val)+1) ∧ ans.length=258 ∧ z.cycles≤5100100):=by
  obtain ⟨head,ready,hr,hmem,start⟩:=HeaderShort.form s sk pc core.stack core.tree core.key0 core.key1 j d.counter d.factor core.domain d.first d.endPtr d.inc
  let a:=HeaderCode.b12ac (HeaderCode.b127c s)
  have hm:∀x,Domain x→a.getMem x=s.getMem x:=by
    intro x h;apply hmem;rcases h with l|u|b <;> tauto
  have st:=keepCore core (fun r h=>hr r ((by decide : ∀r, r ∈ special → ¬ r ∈ [.x10,.x13,.x14,.x15]) r h))
      (fun x hx=>hm x (headerCore x hx))
  have done:=body j a sk prior st (headerFull full hm) len ready start ((hr .x22 (by decide)).trans d.stride) ((hr .x23 (by decide)).trans d.pool)
  have combined:=SimRun.steps_then head done
  apply (combined.then_steps_var (M:=2) (Q:=_) ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t ans fee ⟨cz,res,_,rfl⟩ _
  have prev: same s t regs:=fun r h=>(res.preserved r h).trans (hr r ((by decide : ∀r, r ∈ regs → ¬ r ∈ [.x10,.x13,.x14,.x15]) r h))
  obtain ⟨steps,atPc,idx,fr,keep⟩:=shortEdge t j res.pc ((prev .x24 (by decide)).trans d.counter) ((prev .x9 (by decide)).trans d.stop)
  have out:=keepCore res.state (fun r h=>fr r ((by decide : ∀r, r ∈ special → ¬ r ∈ [.x24]) r h)) (fun x _=>keep x)
  have outside:=full_keep res.full (fun x _=>keep x)
  have len2:=res.length
  have count:queryCount (6+j.val)=258:=by fin_cases j <;> rfl
  change ans.length=queryCount (6+j.val) at len2;rw [count] at len2
  have cap:=res.budget
  refine ⟨2,2,_,le_rfl,steps,atPc,out,⟨idx,((fr .x25 (by decide)).trans (prev .x25 (by decide))).trans d.factor,
    ((fr .x8 (by decide)).trans (prev .x8 (by decide))).trans d.endPtr,
    ((fr .x27 (by decide)).trans (prev .x27 (by decide))).trans d.inc,
    ((fr .x22 (by decide)).trans (prev .x22 (by decide))).trans d.stride,
    ((fr .x23 (by decide)).trans (prev .x23 (by decide))).trans d.pool,
    ((fr .x9 (by decide)).trans (prev .x9 (by decide))).trans d.stop,
    ((fr .x26 (by decide)).trans (prev .x26 (by decide))).trans d.first,
    (keep _).trans (res.shadow.trans ((hmem _ (by tauto)).trans d.shadow))⟩,outside,len2,by change 18+cz.cycles+2≤5100100;omega⟩
#print axioms advance
end ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Short
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Tail296
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortState Cohorts CohortTransfer PacketContract
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev regs : List Reg := [.x25]
abbrev fixed : List (Reg×Word) := []
theorem body  (s:MachineState)(sk:SecretKey)(prior:List Dig)
    (state:State s sk)(full:PoolTranscript.Full s prior (13))(len:prior.length=3120)
    (ready:Tail296Packet.Ready s sk (3120) 0)
    : SimRun keygenImage s (batch (fun k=>ask (privateQuery sk 45 3 0 k)) 150 (3120)) 3505000
       (fun t ans fee=>Done s t sk prior ans 13 0x13c8#64 regs fixed fee) :=by
  let i:Fin 14:=13
  have values : (cohort i.val).firstQuery=3120 ∧ queryCount i.val=150 ∧ group i=296:=by
    decide
  have keep : ∀r, r ∈ (regs ++ special) → (¬ r ∈ Tail296Packet.site.regs) ∧ (¬ r ∈ callerSaved) :=by decide +kernel
  have runner:=CohortMachine.execute Tail296Packet.site i s sk prior state full (values.1.symm ▸ len)
    (by change Tail296Packet.Ready s sk _ _;rw [values.1];exact ready) (by rw [values.2.1];rfl)
    regs fixed (by decide +kernel) 0x13c8#64 (by decide) keep
  have stage:=runner (by
    intro t here saved
    have stop:=here.pc
    rw [values.2.1] at stop
    obtain ⟨step,pc,raw,num,out,ra,fr,mem⟩:=CohortTransfer.tail296 t stop
    refine ⟨_,6,6,step,by decide,by decide,pc,raw,by rw [values.2.2];exact num,out,ra,?_,?_,mem⟩
    · intro r hr;exact fr r ((by decide +kernel : ∀r, r ∈ (regs++special) → ¬ r ∈[.x1,.x10,.x11,.x12]) r hr)
    · intro rw h;exact False.elim (List.not_mem_nil h))
  simpa only [values.1,values.2.1] using stage
#print axioms body
end ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Tail296
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Tail44
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortState Cohorts CohortTransfer PacketContract
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev regs : List Reg := []
abbrev fixed : List (Reg×Word) := [(.x9,0x22f000#64)]
theorem body  (s:MachineState)(sk:SecretKey)(prior:List Dig)
    (state:State s sk)(full:PoolTranscript.Full s prior (5))(len:prior.length=1290)
    (ready:Tail44Packet.Ready s sk (1290) 0)
    : SimRun keygenImage s (batch (fun k=>ask (privateQuery sk 45 3 0 k)) 24 (1290)) 3505000
       (fun t ans fee=>Done s t sk prior ans 5 0x1258#64 regs fixed fee) :=by
  let i:Fin 14:=5
  have values : (cohort i.val).firstQuery=1290 ∧ queryCount i.val=24 ∧ group i=44:=by
    decide
  have keep : ∀r, r ∈ (regs ++ special) → (¬ r ∈ Tail44Packet.site.regs) ∧ (¬ r ∈ callerSaved) :=by decide +kernel
  have runner:=CohortMachine.execute Tail44Packet.site i s sk prior state full (values.1.symm ▸ len)
    (by change Tail44Packet.Ready s sk _ _;rw [values.1];exact ready) (by rw [values.2.1];rfl)
    regs fixed (by decide +kernel) 0x1258#64 (by decide) keep
  have stage:=runner (by
    intro t here saved
    have stop:=here.pc
    rw [values.2.1] at stop
    obtain ⟨step,pc,raw,num,out,ra,fr,mem⟩:=CohortTransfer.tail44 t stop
    refine ⟨_,6,6,step,by decide,by decide,pc,raw,by rw [values.2.2];exact num,out,ra,?_,?_,mem⟩
    · intro r hr;exact fr r ((by decide +kernel : ∀r, r ∈ (regs++special) → ¬ r ∈[.x1,.x9,.x10,.x11,.x12]) r hr)
    · intro rw h; simp only [fixed,List.mem_singleton] at h;subst rw;rfl)
  simpa only [values.1,values.2.1] using stage
#print axioms body
end ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Tail44
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Tail44
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortState Cohorts CohortTransfer PacketContract HeaderCode
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
theorem advance (s:MachineState)(sk:SecretKey)(prior:List Dig)
 (pc:s.pc=0x11b4#64)(core:State s sk)(d:CohortBoot.Deep s 5)
 (full:PoolTranscript.Full s prior 5)(len:prior.length=1290) :
 SimRun keygenImage s (batch (fun k=>ask (privateQuery sk 45 3 0 k)) 24 1290) 3505040
 (fun t ans z=>t.pc=0x127c#64 ∧ State t sk ∧ CohortBoot.Short t 0 ∧
   PoolTranscript.Full t (prior++ans) 6 ∧ ans.length=24 ∧ z.cycles≤5100100):=by
  obtain ⟨head,ready,hr,hmem,shadow⟩:=HeaderTail44.form s sk pc core.stack core.tree core.key0 core.key1 d.top
  let a:=b11e4 (b11b4 s)
  have st:=keepCore core (fun r h=>hr r ((by decide : ∀r, r ∈ special → ¬ r ∈ [.x10,.x13,.x14,.x15]) r h))
      (fun x hx=>hmem x (headerCore x hx))
  have done:=body a sk prior st (headerFull full hmem) len ready
  have combined:=SimRun.steps_then head done
  apply (combined.then_steps_var (M:=9) (Q:=_) ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t ans fee ⟨cz,res,_,rfl⟩ _
  let u:=b1258 t
  have step:=b1258_steps t res.pc (by trivial)
  have fr:RegsPreserved [.x8,.x9,.x10,.x22,.x23,.x24,.x25,.x26,.x27] t u:=SymState.regsPreserved (by decide) t _
  have mem:∀x,u.getMem x=t.getMem x:=fun _=>rfl
  have out:=keepCore res.state (fun r h=>fr r ((by decide : ∀r, r ∈ special → ¬ r ∈ [.x8,.x9,.x10,.x22,.x23,.x24,.x25,.x26,.x27]) r h)) (fun x _=>mem x)
  have carry:t.getReg .x9=0x22f000#64:=res.fresh (.x9,0x22f000#64) (by decide)
  have pool:u.getReg .x23=0x22f420#64:=by change BinOp.eval (.w .add) (t.getReg .x9) 0x420#64=_;rw [carry];rfl
  have cap:=res.budget
  refine ⟨9,9,u,le_rfl,step,rfl,out,⟨rfl,rfl,rfl,rfl,rfl,pool,rfl,rfl,(mem _).trans (res.shadow.trans shadow)⟩,
    full_keep res.full (fun x _=>mem x),res.length,by change 17+cz.cycles+9≤5100100;omega⟩
#print axioms advance
end ShrincsGolfCandidate.Caps2833.KG.CohortMachine.Tail44
end
