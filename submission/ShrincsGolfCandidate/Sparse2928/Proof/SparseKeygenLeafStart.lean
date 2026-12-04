import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenClear
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenTip
namespace ShrincsGolfCandidate.Sparse2928.KeygenLeafStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenChain
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

def start := pin SymState.init .x2 sp
shrincs_block setup := pathRun {} Images.keygenImage 0x1710 8 0x1270 start
def ret := pin (pin start .x1 0x1284) .x9 20
shrincs_block resume := pathRun {} Images.keygenImage 0x12d8 16 0x1720 ret

def held (r : Reg) := r∈[Reg.x2,.x8,.x19,.x22,.x23,.x24,.x25,.x27]
def area (a : Word) := (a.toNat<0xff9aa8 ∨ 0xff9ce8≤a.toNat) ∧ a≠0xff9a38 ∧ a≠0xff9a40

structure Entry (s : MachineState) (l : Nat) : Prop where
  pc : s.pc=0x1270
  stack : s.getReg .x2=sp
  loop : s.getReg .x9=20
  leaf : s.getReg .x18=BitVec.ofNat 64 l
  base : s.getMem 0xff9a00=12288
  unselected : s.getMem 0xff99e0=0

structure Output (s t : MachineState) (l : Nat) : Prop where
  pc : t.pc=0x12d8
  digit : t.getReg .x20=0
  core : t.getReg .x9=BitVec.ofNat 64 (12288+65536*l)
  leaf : t.getReg .x26=BitVec.ofNat 64 l
  selected : t.getReg .x21=0
  savedShift : t.getMem 0xff9a38=BitVec.ofNat 64 (65536*l)
  savedLeaf : t.getMem 0xff9a40=BitVec.ofNat 64 l
  regs (r) : held r→t.getReg r=s.getReg r
  mem (a : Word) : area a→t.getMem a=s.getMem a

private theorem frame (s : MachineState) (a : Word) (h₁ : a≠0xff9a38) (h₂ : a≠0xff9a40) :
    (resume.res.toState s).getMem a=s.getMem a := by
  apply Result.toState_getMem_frame
  intro z hz
  simp only [resume.res,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact h₂
  · exact h₁

theorem run (s : MachineState) (l : Fin 256) (h : Entry s l.val) :
    ∃ t,Steps Images.keygenImage s 2327 2327 t ∧ Output s t l.val := by
  let u:=setup.res.toState s
  have startRun:=path_steps setup (s:=s) trivial (pin_entry (init_entry s h.pc) h.stack)
  have st : KeygenClear.Byte 0xff9aa8 576 u 0 := ⟨rfl,rfl,rfl⟩
  obtain ⟨v,body,f,done⟩:=KeygenClear.loop 0xff9aa8 576 (by decide) (by decide) u st 576 (by decide)
  have treg (r : Reg) (hr : held r) : v.getReg r=s.getReg r := by
    apply (f.regs r ?_).trans ?_
    · cases r <;> first | (unfold KeygenClear.keep;decide) | exact False.elim (absurd hr (by unfold held;decide))
    · cases r <;> first | exact False.elim (absurd hr (by unfold held;decide)) | exact h.stack.symm | rfl
  have sp' := (treg .x2 (by unfold held;decide)).trans h.stack
  have rr : v.getReg .x1=0x1284 := (f.regs .x1 (by unfold KeygenClear.keep;decide)).trans rfl
  have limit : v.getReg .x9=20 := (f.regs .x9 (by unfold KeygenClear.keep;decide)).trans h.loop
  have n : v.getReg .x18=BitVec.ofNat 64 l.val := (f.regs .x18 (by unfold KeygenClear.keep;decide)).trans h.leaf
  have adr : v.getMem 0xff9a00=12288 := (f.mem _ (Or.inl (by decide))).trans h.base
  have target : v.getMem 0xff99e0=0 := (f.mem _ (Or.inl (by decide))).trans h.unselected
  have last:=path_steps resume (s:=v) trivial (pin_entry (pin_entry (pin_entry (init_entry v done.pc) sp') rr) limit)
  refine ⟨_,(startRun.trans body).trans last,rfl,rfl,?_,?_,?_,?_,n,?_,?_⟩
  · change (v.getReg .x18 <<< 16)+v.getMem 0xff9a00=_
    rw [n,adr];clear * - l;revert l;decide +kernel
  · change (((v.getReg .x18 <<< 16)+v.getMem 0xff9a00) >>> 16)=_
    rw [n,adr];clear * - l;revert l;decide +kernel
  · change (v.getMem 0xff99e0 &&& _)=_;rw [target];apply BitVec.zero_and
  · change v.getReg .x18 <<< 16=_;rw [n];clear * - l;revert l;decide +kernel
  · intro r hr;apply Eq.trans _ (treg r hr)
    cases r <;> first | exact False.elim (absurd hr (by unfold held;decide)) | exact sp'.symm | rfl
  · intro a ha;exact (frame v a ha.2.1 ha.2.2).trans (f.mem a ha.1)
end ShrincsGolfCandidate.Sparse2928.KeygenLeafStart
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLeafStart.run
