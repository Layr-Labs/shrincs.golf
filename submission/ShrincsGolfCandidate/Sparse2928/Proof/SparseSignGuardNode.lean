import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardSelect
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardValue
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardTip
namespace ShrincsGolfCandidate.Sparse2928.SignGuardNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardClimb
set_option maxHeartbeats 800000
set_option maxRecDepth 16500
def kept (r:Reg):Bool := !([Reg.x5,.x10,.x11,.x12,.x17,.x23,.x26,.x30,.x31].contains r)
def protects (a:Word) := SignGuardStart.protectedMem a ∧ (a.toNat<dst ∨ dst+32≤a.toNat)
def disjoint (a:Word) (j:Nat):=∀ k:Fin 3,a≠SignGuardPair.lane j k.val
theorem slot_safe (slot:Fin 180) (k:Fin 3):protects (lane slot k):=by
  unfold protects SignGuardStart.protectedMem;revert slot k;decide +kernel
theorem slot_distinct (slot:Fin 180) (k:Fin 3) (node:Fin 16):disjoint (lane slot k) node.val:=by
  intro z
  have h (slot:Fin 180) (k:Fin 3) : 0xffe178≤(lane slot k).toNat:=by revert slot k;decide +kernel
  have g (j:Fin 16) (v:Fin 3):(SignGuardPair.lane j.val v.val).toNat<0xffe178:=by revert j v;decide +kernel
  intro eq;exact (Nat.not_lt_of_ge ((congrArg BitVec.toNat eq)▸h slot k)) (g node z)
structure Input (s:MachineState) (slot:Fin 180) (row:Fin 11) (node route:Fin 16) (level:Fin 4) (cap digit:Fin 12)
    (n:Fin 17) (owner:Word) (x:Node129):Prop where
  pc:s.pc=0x1d6c
  stack:s.getReg .x2=sp
  buf:s.getReg .x22=0xffdc98
  pad:s.getReg .x21=0xffdcd8
  one:s.getReg .x24=0x200000000
  table:s.getReg .x25=0xffab18
  idx:s.getReg .x17=W node.val
  edge:s.getReg .x6=W route.val
  digitValid:accessValid (s.getReg .x7) 4=true
  digitValue:s.getWord32 (s.getReg .x7)=(W digit.val).truncate 32
  tag:s.getReg .x29=VerifyForestChain.base row.val 0 level.val 0
  addr:s.getReg .x9=owner
  length:s.getReg .x15=W cap.val
  width:s.getReg .x16=W n.val
  saved:s.getReg .x28=lane slot 0
  words (j:Fin 3):s.getMem (SignGuardPair.lane node.val j.val)=which x j
structure Output (s t:MachineState) (slot:Fin 180) (node n:Nat) (result:Node129×Option Node129):Prop where
  pc:t.pc=if node+1=n then 0x1e34 else 0x1d6c
  idx:t.getReg .x17=W (node+1)
  tip (k:Fin 3):t.getMem (SignGuardPair.lane node k.val)=which result.1 k
  opening (k:Fin 3):t.getMem (lane slot k)=match result.2 with | none=>s.getMem (lane slot k) | some y=>which y k
  regs (r:Reg):kept r=true→t.getReg r=s.getReg r
  mem (a:Word):protects a→nonlane a slot→disjoint a node→t.getMem a=s.getMem a

theorem run (ans:Tape) (atCall:Nat) (s:MachineState) (slot:Fin 180) (row:Fin 11) (node route:Fin 16) (level:Fin 4)
    (cap digit:Fin 12) (n:Fin 17) (addr:Word) (x:Node129) (ok:digit.val≤cap.val)
    (h:Input s slot row node route level cap digit n addr x):
    let mark:=SignGuardSelect.mark (s.getReg .x18) (s.getReg .x19) route.val node.val cap.val digit.val
    let result:=iterate ans atCall row.val node.val level.val mark addr 0 x cap.val
    ∃ t k c,Trace Images.signImage ans atCall s k c cap.val cap.val t ∧ k≤34+28*cap.val ∧ c≤34+157*cap.val ∧
      Output s t slot node.val n.val result :=by
  intro mark result
  obtain ⟨u,a,f,ab,choice⟩:=SignGuardSelect.run s route node cap digit ok h.pc h.edge h.idx h.length h.digitValid h.digitValue
  have sel (r:Reg) (h:r∉[Reg.x10,.x11,.x30]):u.getReg r=s.getReg r :=by
    apply choice.regs <;> intro eq <;> subst r <;> exact False.elim (absurd h (by decide))
  have mem (a:Word):u.getMem a=s.getMem a:=congrFun choice.mem a
  have st:SignGuardStart.Input u slot row.val node.val level.val cap.val mark addr x :=⟨choice.pc,
    (sel _ (by decide)).trans h.stack,(sel _ (by decide)).trans h.buf,(sel _ (by decide)).trans h.pad,
    (sel _ (by decide)).trans h.one,(sel _ (by decide)).trans h.table,(sel _ (by decide)).trans h.idx,
    (sel _ (by decide)).trans h.tag,(sel _ (by decide)).trans h.addr,(sel _ (by decide)).trans h.length,
    (sel _ (by decide)).trans h.saved,choice.watch,fun j=>(mem _).trans (h.words j)⟩
  obtain ⟨v,prep,vs⟩:=SignGuardStart.run u slot row node level cap.val mark addr x st
  have bm:mark<72:=by dsimp [mark,SignGuardSelect.mark];split <;> have:=cap.isLt <;> omega
  obtain ⟨w,k,c,chain,kb,cb,last,vals,effect⟩:=SignGuardClimb.run ans atCall row.val node.val level.val mark addr 0 cap.val x v
    slot row.isLt node.isLt (by have:=level.isLt;omega) bm (by have:=cap.isLt;omega) vs.pc vs.state
  have reg0 (r:Reg) (hr:r∈[Reg.x17,.x16]):w.getReg r=s.getReg r:=by
    apply (effect.regs r ?_).trans ((vs.regs r ?_).trans (sel r ?_))
    all_goals cases r <;> first | rfl | (decide) | exact False.elim (absurd hr (by decide))
  obtain ⟨t,store,ts⟩:=SignGuardTip.run w node n result.1 last ((effect.regs _ (by decide)).trans vs.pointer)
    ((reg0 _ (by decide)).trans h.idx) ((reg0 _ (by decide)).trans h.width) vals.low vals.high vals.top
  have tr:=Trace.ordinary (f.trans prep) (chain.trans (Trace.ofSteps store))
  refine ⟨t,_,_,tr,by omega,by omega,ts.pc,ts.idx,ts.words,?_,?_,?_⟩
  · intro k
    apply (ts.mem _ (slot_distinct slot k node)).trans
    have hv:=effect.value k
    change w.getMem (lane slot k)=(match result.2 with | none=>v.getMem (lane slot k) | some y=>which y k) at hv
    rw [hv];cases result.2
    · exact (vs.mem _ (slot_safe slot k).1).trans (mem _)
    · rfl
  · intro r hr
    apply (ts.regs r ?_).trans ((effect.regs r ?_).trans ((vs.regs r ?_).trans (sel r ?_)))
    all_goals cases r <;> first | rfl | (decide) | cases (show false=true from hr)
  · intro a safe nl nt
    have small:outside a:=⟨by have:=safe.1;unfold SignGuardStart.protectedMem at this;omega,safe.2⟩
    exact (ts.mem a nt).trans ((effect.mem a small nl).trans ((vs.mem a safe.1).trans (mem a)))
end ShrincsGolfCandidate.Sparse2928.SignGuardNode
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardNode.run
