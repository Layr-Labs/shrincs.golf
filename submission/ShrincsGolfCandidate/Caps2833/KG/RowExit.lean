import ShrincsGolfCandidate.Caps2833.KG.LeafStore

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash.RowGates
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer Signer.TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open LeafCallBlock
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

structure BeforeExit (s:MachineState) (d:Fin 9) extends Constants s where
  pc:s.pc=0x1594#64
  depth:s.getReg .x29=.ofNat 64 (8-d.val)
  originalTag:s.getReg .x23=tag 3 (d.val+1) 0

def safeLink (x:Word) : Prop := x=0xdfffc8#64 ∨ x=0xdffff8#64

theorem sideLink {s t:MachineState} {p n:Nat} (bound:p+n≤1024) (f:Row.frame s t p n) (x:Word) (hx:safeLink x) : t.getMem x=s.getMem x:=by
  apply f x
  · rcases hx with rfl|rfl <;> unfold scratchOutside <;> decide
  · intro j;rcases hx with rfl|rfl <;> fin_cases j <;> decide
  · rintro ⟨j,room,k,eq⟩
    have low: (Row.cursor p j k).toNat<0x30000:=(span (⟨p+j,by omega⟩:Fin 2048) k).2
    rw [←eq] at low
    rcases hx with rfl|rfl <;> exact absurd low (by decide)

theorem fromLoop {s t:MachineState} (d:Fin 9) (b:Body s d) {xs:List Logical.Dig} {cost:ExecCost}
    (result:Row.Done s t 3 0 (d.val+1) (2^(8-d.val)) 0 (rowWidth false 3 (d.val+1)) xs cost) : BeforeExit t d:=by
  have cap:∀ i:Fin 9,2^(8-i.val)+rowWidth false 3 (i.val+1)≤1024:=by decide +kernel
  have f:=result.regs
  have fixed:=result.cursor.toFixed
  have saved (x:Word)(o:safeLink x):t.getMem x=s.getMem x:=sideLink (cap d) result.side x o
  have st:Stable t:=⟨fixed.site,fixed.stack,fixed.root,(f .x24 (by decide)).trans b.skip,
    (saved _ (Or.inl rfl)).trans b.skipLink,(saved _ (Or.inr rfl)).trans b.outerLink⟩
  have c:Constants t:=⟨st,fixed,(f .x14 (by decide)).trans b.initial,(f .x15 (by decide)).trans b.one,
    (f .x13 (by decide)).trans b.step,(f .x28 (by decide)).trans b.delta⟩
  exact ⟨c,result.pc,(f .x29 (by decide)).trans b.depth,(f .x23 (by decide)).trans b.originalTag⟩

private theorem nextPrice: ∀ d:Fin 8,
    BitVec.ofNat 64 (8-d.val)+0xffffffffffffffff#64=BitVec.ofNat 64 (8-(d.val+1)) ∧
    (BitVec.ofNat 64 (8-d.val) != 0#64)=true ∧ tag 3 (d.val+1) 0+4096#64=tag 3 (d.val+1+1) 0:=by decide +kernel

theorem next (s:MachineState)(d:Fin 8)(b:BeforeExit s ⟨d.val,by have:=d.isLt;omega⟩) :
  let t:=b1594 s
  Steps keygenImage s 3 3 t ∧ StartRow t ⟨d.val+1,by have:=d.isLt;omega⟩ ∧ ∀ x,t.getMem x=s.getMem x:=by
  let t:=b1594 s
  have f:=nextPrice d
  have c:Constants t:=⟨⟨b.tree,b.stack,b.root,b.skip,b.skipLink,b.outerLink⟩,⟨b.stack,b.toFixed.stride,b.toFixed.pool,b.tree,b.root,b.toFixed.modulus,b.toFixed.factor⟩,b.initial,b.one,b.step,b.delta⟩
  refine ⟨b1594_steps s b.pc (by trivial),⟨c,?_,?_,?_⟩,fun _=>rfl⟩
  · change (if s.getReg .x29 != 0#64 then 0x1474#64 else 0x15a0#64)=_;rw [b.depth];exact if_pos f.2.1
  · change s.getReg .x29+0xffffffffffffffff#64=_;rw [b.depth];exact f.1
  · change s.getReg .x23+s.getReg .x13=_;rw [b.originalTag,b.step];exact f.2.2

theorem last (s:MachineState) (pc:s.pc=0x1594#64)(depth:s.getReg .x29=0#64) :
  let t:=b1594 s
  Steps keygenImage s 3 3 t ∧ t.pc=0x15a0#64 ∧ RegsPreserved [.x10,.x23] s t ∧ ∀x,t.getMem x=s.getMem x:=by
  refine ⟨b1594_steps s pc (by trivial),?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change (if s.getReg .x29 != 0#64 then _ else _)=_;rw [depth];rfl

#print axioms fromLoop
#print axioms next
#print axioms last
end ShrincsGolfCandidate.Caps2833.KG.TreeHash.RowGates
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash.RowGates
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer Signer.TreeNodes OracleComp OracleSpec Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open LeafCallBlock
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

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

private theorem ready_mem (s t:MachineState) (d:Nat) (v:Nat→Dig)(ready:Heap.Ready s d v)(f:∀x,t.getMem x=s.getMem x) : Heap.Ready t d v:=
  fun i h=>by simpa only [has,f] using ready i h

private theorem tail_mem {s t:MachineState} {ls:List LeafResult}(h:Heap.Tail s ls)(f:∀x,t.getMem x=s.getMem x) : Heap.Tail t ls:=
  fun i lo hi=>by simpa only [has,f] using h i lo hi

private theorem dims : ∀d:Fin 8,
    let base:=2^(8-d.val)
    let n:=rowWidth false 3 (d.val+1)
    0<base ∧ base+0+n≤1024 ∧ 0+n≤base ∧ n>0 ∧ n≤128 :=by decide +kernel

structure At (s:MachineState) (d:Fin 9)(ls:List LeafResult)(rs:Rows) : Prop where
  enter : StartRow s d
  heap : Heap.Ready s d.val (rs d.val)
  short : d.val=0→Heap.Tail s ls

theorem row (s:MachineState) (d:Fin 8) (ls:List LeafResult) (rs:Rows)
    (atRow:At s ⟨d.val,by have:=d.isLt;omega⟩ ls rs) :
    let b:=rowWidth false 3 (d.val+1)
    SimRun keygenImage s (batch (fun j=>ask (Row.message 3 0 (d.val+1) (rs d.val) j)) b 0) 8074
      (fun t vals c=>At t ⟨d.val+1,by have:=d.isLt;omega⟩ ls (storeRow rs (d.val+1) (fun i=>Row.rowValues ls d.val i vals)) ∧ c.cycles≤100000) :=by
  let k:Fin 9:=⟨d.val,by have:=d.isLt;omega⟩
  let n:=rowWidth false 3 (d.val+1)
  let base:=2^(8-d.val)
  obtain ⟨pos,slots,width,nn,nn128⟩:=dims d
  obtain ⟨a,boot,ready,mem⟩:=enter s k atRow.enter
  have heap:=ready_mem s a _ _ atRow.heap mem
  have tail (z:d.val=0):Heap.Tail a ls:=tail_mem (atRow.short z) mem
  have equal : Row.base k=base:=by dsimp only [Row.base,k,base];congr 1;omega
  have inputs:=Row.inputs a k (rs d.val) heap
  rw [equal] at inputs
  have stage:=Row.run a 3 0 (d.val+1) base 0 n (rs d.val) pos slots width (by
    rw [if_neg (by change n≠0;exact Nat.ne_of_gt nn)];exact ready.pc) ready.index inputs
  have combined:=SimRun.steps_then boot stage
  apply (combined.then_steps_var (M:=3) (Q:=fun t vals c=>At t ⟨d.val+1,by have:=d.isLt;omega⟩ ls (storeRow rs (d.val+1) (fun i=>Row.rowValues ls d.val i vals)) ∧ c.cycles≤100000) ?_).conseq
    (by change 7+63*n+3≤8074;change n≤128 at nn128;omega) (fun _ _ _ p _=>p)
  rintro t vals bill ⟨cost,finish,_,rfl⟩ _
  have pre:=fromLoop k ready finish
  obtain ⟨depart,addr,keep⟩:=next t d pre
  have written:=Row.outputs a t k ls vals (by simpa only [equal,Nat.add_zero] using finish.values) finish.length (by simpa only [equal,Nat.add_zero] using finish.side) tail
  have kept:=ready_mem t (b1594 t) _ _ written keep
  have bound:=finish.bill
  refine ⟨3,3,_,le_rfl,depart,⟨addr,?_,fun z=>False.elim (Nat.succ_ne_zero d.val z)⟩,?_⟩
  · simpa [storeRow,k] using kept
  · rw [bound];change n≤128 at nn128
    change 7+(83+ORACLE_QUERY_RISCV_CYCLES)*n+3≤100000;unfold ORACLE_QUERY_RISCV_CYCLES;omega

theorem firstRows (s:MachineState) (ls:List LeafResult) (first:StartRow s 0) (loaded:Heap.Loaded s ls)
    (d:Nat) (hd:d≤8) :
    SimRun keygenImage s (rowsProgram false 3 0 ls d) (8074*d) (fun t vals fee=>At t ⟨d,by omega⟩ ls vals ∧ fee.cycles≤100000*d) :=by
  induction d with
  | zero=>
    rw [rowsProgram]
    apply (SimRun.of_steps_val _ (Steps.refl (image:=keygenImage) s)).conseq (by decide)
    rintro u a c ⟨rfl,rfl,rfl⟩ _
    obtain ⟨heap,short⟩:=Heap.enter loaded
    exact ⟨⟨first,heap,fun _=>short⟩,by decide⟩
  | succ d ih=>
    let k:Fin 8:=⟨d,by omega⟩
    rw [rowsProgram,show 8074*(d+1)=8074*d+8074 by omega]
    have prev:=ih (by omega)
    apply SimRun.bind_flat prev
    rintro u rs previous ⟨stage,prior⟩ _
    let g:=fun vs=>storeRow rs (d+1) (fun i=>Row.rowValues ls d i vs)
    have run:=row u k ls rs stage
    have mapped:=SimRun.bind_pure g run
    simp only [show ((3:Nat)=3)=True by decide,true_and]
    apply mapped.conseq le_rfl
    rintro t _ fee ⟨vs,⟨pos,bound⟩,rfl⟩ _
    exact ⟨pos,by simp only [ExecCost.add];omega⟩

#print axioms row
#print axioms firstRows
end ShrincsGolfCandidate.Caps2833.KG.TreeHash.RowGates
end
