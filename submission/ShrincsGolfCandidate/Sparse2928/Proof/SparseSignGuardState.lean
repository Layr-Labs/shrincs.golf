import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardCapture
namespace ShrincsGolfCandidate.Sparse2928.SignGuardClimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

abbrev W (k:Nat) : Word := BitVec.ofNat 64 k
/-- Zero denotes an unselected leaf. Positive marks denote intermediate indices plus one. -/
def clock (mark step : Nat) : Word := W mark-W (step+1)
structure State (s : MachineState) (slot:Fin 180) (l leaf d step n mark : Nat) (addr : Word) (x : Node129)
    : Prop extends Values s l leaf d step addr x where
  slotReg : s.getReg .x28=lane slot 0
  todo : s.getReg .x26=W n
  watch : s.getReg .x30=clock mark step

def selection (mark step:Nat) (x:Node129) : Option Node129 := if mark=step+1 then some x else none
structure Effect (s t : MachineState) (slot:Fin 180) (v:Option Node129) : Prop where
  regs (r : Reg) : keep r=true → t.getReg r=s.getReg r
  mem (a : Word) : outside a → (∀ q,a≠lane slot q) → t.getMem a=s.getMem a
  value (q : Fin 3) : t.getMem (lane slot q) = match v with
    | none=>s.getMem (lane slot q)
    | some x=>which x q

theorem Effect.trans {s t u slot v w} (a:Effect s t slot v) (b:Effect t u slot w):
    Effect s u slot (w.orElse fun _=>v) := by
  refine ⟨fun r hr=>(b.regs r hr).trans (a.regs r hr),fun n ho hh=>(b.mem n ho hh).trans (a.mem n ho hh),?_⟩
  intro q
  cases w
  · exact (b.value q).trans (a.value q)
  · exact b.value q

theorem Effect.after {s t u slot v} (a:Effect s t slot v) (b:Frame t u) : Effect s u slot v :=
  ⟨fun r hr=>(b.regs r hr).trans (a.regs r hr),fun n ho hn=>(b.mem n ho).trans (a.mem n ho hn),
   fun q=>(b.mem _ (lane_out slot q)).trans (a.value q)⟩

theorem clock_zero (m k : Fin 72) : clock m.val k.val=0 ↔ m.val=k.val+1 := by
  revert m k;decide +kernel

theorem clock_prev (m k : Fin 72) : BinOp.eval (.w .add) (clock m.val k.val) (-1) = clock m.val (k.val+1) := by
  revert m k;decide +kernel

theorem todo_prev (n : Fin 71) : BinOp.eval (.w .add) (W (n.val+1)) (-1) = W n.val := by revert n;decide +kernel

def nonlane (a:Word) (s:Fin 180) := ∀ q,a≠lane s q
private theorem beforeSlots (a:Nat) (slot:Fin 180) (h:a<0xffe178) : nonlane (W a) slot := by
  intro q eq
  have e:=congrArg BitVec.toNat eq
  have bs:=slot.isLt;have bq:=q.isLt
  simp only [lane,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a<2^64 by omega),
      Nat.mod_eq_of_lt (show 0xffe178+24*slot.val+8*q.val<2^64 by omega)] at e
  omega

structure Passage (s t:MachineState) (slot:Fin 180) (v:Option Node129) : Prop where
  regs (r : Reg) : t.getReg r=s.getReg r
  mem (a : Word) : nonlane a slot → t.getMem a=s.getMem a
  effect : Effect s t slot v

theorem State.pass {s t slot l i j a n m addr x val} (h:State s slot l i j a n m addr x)
    (p:Passage s t slot val) : State t slot l i j a n m addr x := by
  exact ⟨⟨(p.regs _).trans h.stack,(p.regs _).trans h.buf,(p.regs _).trans h.one,(p.regs _).trans h.header,
    (p.regs _).trans h.low,(p.regs _).trans h.high,(p.regs _).trans h.top,
    (p.mem _ (beforeSlots _ _ (by decide))).trans h.address,
    (p.mem _ (beforeSlots _ _ (by decide))).trans h.z4,(p.mem _ (beforeSlots _ _ (by decide))).trans h.z5,
    (p.mem _ (beforeSlots _ _ (by decide))).trans h.z6,(p.mem _ (beforeSlots _ _ (by decide))).trans h.z7⟩,
    (p.regs _).trans h.slotReg,(p.regs _).trans h.todo,(p.regs _).trans h.watch⟩

theorem beforeGate (s:MachineState) (slot:Fin 180) (l i j step n mark:Nat) (addr:Word) (x:Node129)
    (h:State s slot l i j step n mark addr x) (pc:s.pc=0x1dcc) (hm:mark<72) (hs:step<72) :
    ∃ t k,Steps Images.signImage s k k t ∧ k≤4 ∧ t.pc=0x1ddc ∧ Passage s t slot (selection mark step x) := by
  have clk:=clock_zero (⟨mark,hm⟩:Fin 72) (⟨step,hs⟩:Fin 72)
  by_cases yes:mark=step+1
  · obtain ⟨t,tr,stop,regs,mem⟩:=capture s slot x pc h.slotReg (h.watch.trans (clk.mpr yes)) h.low h.high h.top
    refine ⟨t,4,tr,by decide,stop,regs,mem.mem,⟨fun r _=>regs r,fun a _ h=>mem.mem a h,?_⟩⟩
    simpa only [selection,if_pos yes,Stored] using mem.values
  · have nz:s.getReg .x30≠0:=fun eq=>yes (clk.mp (h.watch.symm.trans eq))
    obtain ⟨tr,stop,regs,mem⟩:=skipCapture s pc nz
    refine ⟨_,1,tr,by decide,stop,regs,fun a _=>mem a,⟨fun r _=>regs r,fun a _ _=>mem a,?_⟩⟩
    simpa only [selection,if_neg yes] using fun q : Fin 3=>mem (lane slot q)

end ShrincsGolfCandidate.Sparse2928.SignGuardClimb
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardClimb.beforeGate
