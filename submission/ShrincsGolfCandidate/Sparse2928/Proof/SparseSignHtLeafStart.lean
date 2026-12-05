import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtClear
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtTip
namespace ShrincsGolfCandidate.Sparse2928.SignHtLeafStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open SignHtWalk
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

def start := pin SymState.init .x2 sp
shrincs_block setup := pathRun {} Images.signImage 0x2e74 7 0x231c start
def ret := pin start .x1 0x232c
shrincs_block resume20 := pathRun {} Images.signImage 0x2380 16 0x2e84 (pin ret .x9 20)
shrincs_block resume21 := pathRun {} Images.signImage 0x2380 16 0x2e84 (pin ret .x9 21)
shrincs_block resume22 := pathRun {} Images.signImage 0x2380 16 0x2e84 (pin ret .x9 22)
open _root_.Sparse2928.Digits
def resume (l:Fin 4):Result:=match l.val with | 0|1=>resume21.res | 2=>resume22.res | _=>resume20.res
theorem resume_steps (s:MachineState) (l:Fin 4) (pc:s.pc=0x2e84) (ra:s.getReg .x1=0x232c)
    (stk:s.getReg .x2=sp) (len:s.getReg .x9=BitVec.ofNat 64 (htL l)) :
    Steps Images.signImage s 15 15 ((resume l).toState s) :=by
  fin_cases l
  · exact path_steps resume21 trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) stk) ra) len)
  · exact path_steps resume21 trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) stk) ra) len)
  · exact path_steps resume22 trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) stk) ra) len)
  · exact path_steps resume20 trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) stk) ra) len)


def held (r : Reg) := r∈[Reg.x2,.x8,.x19,.x22,.x23,.x24,.x25,.x27]
def area (a : Word) := (a.toNat<0xff7a58 ∨ 0xff7c98≤a.toNat) ∧ a≠0xff79e8 ∧ a≠0xff79f0

structure Entry (s : MachineState) (layer:Fin 4) (l target : Nat) : Prop where
  pc : s.pc=0x231c
  stack : s.getReg .x2=sp
  loop : s.getReg .x9=BitVec.ofNat 64 (htL layer)
  leaf : s.getReg .x18=BitVec.ofNat 64 l
  base : s.getMem 0xff79b0=BitVec.ofNat 64 (4096*layer.val)
  enabled : s.getMem 0xff7990=1
  selected : s.getMem 0xff79a0=BitVec.ofNat 64 target

structure Output (s t : MachineState) (layer:Fin 4) (l target : Nat) : Prop where
  pc : t.pc=0x2380
  digit : t.getReg .x20=0
  core : t.getReg .x9=BitVec.ofNat 64 (4096*layer.val+65536*l)
  leaf : t.getReg .x26=BitVec.ofNat 64 l
  selected : t.getReg .x21=(if l=target then 1 else 0)
  savedShift : t.getMem 0xff79e8=BitVec.ofNat 64 (65536*l)
  savedLeaf : t.getMem 0xff79f0=BitVec.ofNat 64 l
  regs (r) : held r→t.getReg r=s.getReg r
  mem (a : Word) : area a→t.getMem a=s.getMem a

private theorem frame20 (s : MachineState) (a : Word) (h₁ : a≠0xff79e8) (h₂ : a≠0xff79f0) :
    (resume20.res.toState s).getMem a=s.getMem a := by
  apply Result.toState_getMem_frame
  intro z hz
  simp only [resume20.res,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact h₂
  · exact h₁

private theorem frame21 (s : MachineState) (a : Word) (h₁ : a≠0xff79e8) (h₂ : a≠0xff79f0) :
    (resume21.res.toState s).getMem a=s.getMem a := by
  apply Result.toState_getMem_frame
  intro z hz
  simp only [resume21.res,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact h₂
  · exact h₁

private theorem frame22 (s : MachineState) (a : Word) (h₁ : a≠0xff79e8) (h₂ : a≠0xff79f0) :
    (resume22.res.toState s).getMem a=s.getMem a := by
  apply Result.toState_getMem_frame
  intro z hz
  simp only [resume22.res,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact h₂
  · exact h₁

theorem run (s : MachineState) (layer:Fin 4) (l tg : Fin 1024) (h : Entry s layer l.val tg.val) :
    ∃ t,Steps Images.signImage s 2326 2326 t ∧ Output s t layer l.val tg.val := by
  let u:=setup.res.toState s
  have startRun:=path_steps setup (s:=s) trivial (pin_entry (init_entry s h.pc) h.stack)
  have st : SignHtClear.Byte 0xff7a58 576 u 0 := ⟨rfl,rfl,rfl⟩
  obtain ⟨v,body,f,done⟩:=SignHtClear.loop 0xff7a58 576 (by decide) (by decide) u st 576 (by decide)
  have treg (r : Reg) (hr : held r) : v.getReg r=s.getReg r := by
    apply (f.regs r ?_).trans ?_
    · cases r <;> first | (unfold SignHtClear.keep;decide) | exact False.elim (absurd hr (by unfold held;decide))
    · cases r <;> first | exact False.elim (absurd hr (by unfold held;decide)) | exact h.stack.symm | rfl
  have sp' := (treg .x2 (by unfold held;decide)).trans h.stack
  have rr : v.getReg .x1=0x232c := (f.regs .x1 (by unfold SignHtClear.keep;decide)).trans rfl
  have limit : v.getReg .x9=BitVec.ofNat 64 (htL layer) := (f.regs .x9 (by unfold SignHtClear.keep;decide)).trans h.loop
  have n : v.getReg .x18=BitVec.ofNat 64 l.val := (f.regs .x18 (by unfold SignHtClear.keep;decide)).trans h.leaf
  have adr : v.getMem 0xff79b0=BitVec.ofNat 64 (4096*layer.val) := (f.mem _ (Or.inl (by decide))).trans h.base
  have enabled:v.getMem 0xff7990=1:=(f.mem _ (Or.inl (by decide))).trans h.enabled
  have target:v.getMem 0xff79a0=BitVec.ofNat 64 tg.val:=(f.mem _ (Or.inl (by decide))).trans h.selected
  have last:=resume_steps v layer done.pc rr sp' limit
  have core: ((v.getReg .x18 <<< (16:Nat))+v.getMem 0xff79b0)=BitVec.ofNat 64 (4096*layer.val+65536*l.val):=by
    rw [n,adr];clear * - l layer;revert l layer;decide +kernel
  have leaf: (((v.getReg .x18 <<< (16:Nat))+v.getMem 0xff79b0) >>> (16:Nat))=BitVec.ofNat 64 l.val:=by
    rw [n,adr];clear * - l layer;revert l layer;decide +kernel
  have chosen : (v.getMem 0xff7990 &&& BinOp.eval .sltu (v.getReg .x18 ^^^ v.getMem 0xff79a0) 1) = (if l.val=tg.val then 1 else 0):=by
    rw [enabled,n,target]
    by_cases eq:l=tg
    · subst tg;simp [BinOp.eval]
    · have diff : (BitVec.ofNat 64 l.val ^^^ BitVec.ofNat 64 tg.val) ≠ 0 :=by
        intro z;have h':BitVec.ofNat 64 l.val=BitVec.ofNat 64 tg.val:=BitVec.xor_eq_zero_iff.mp z
        have eq':l.val=tg.val:=by have vv:=congrArg BitVec.toNat h';simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show l.val<2^64 by omega),Nat.mod_eq_of_lt (show tg.val<2^64 by omega)] at vv;exact vv
        exact eq (Fin.ext eq')
      have pos : 1≤(BitVec.ofNat 64 l.val ^^^ BitVec.ofNat 64 tg.val).toNat :=by have ne: (BitVec.ofNat 64 l.val ^^^ BitVec.ofNat 64 tg.val).toNat≠0:=fun h=>diff (BitVec.eq_of_toNat_eq h);omega
      have lt:BitVec.ult (BitVec.ofNat 64 l.val ^^^ BitVec.ofNat 64 tg.val) (1:Word)=false:=by
        unfold BitVec.ult;apply decide_eq_false;exact Nat.not_lt.mpr pos
      change 1 &&& (if BitVec.ult (BitVec.ofNat 64 l.val ^^^ BitVec.ofNat 64 tg.val) (1:Word) then (1:Word) else 0) = _
      rw [lt,if_neg (fun e=>eq (Fin.ext e))];rfl
  have shift:(v.getReg .x18 <<< (16:Nat))=BitVec.ofNat 64 (65536*l.val):=by
    rw [n];clear * - l;revert l;decide +kernel
  refine ⟨_,(startRun.trans body).trans last,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · fin_cases layer <;> rfl
  · fin_cases layer <;> rfl
  · fin_cases layer <;> exact core
  · fin_cases layer <;> exact leaf
  · fin_cases layer <;> exact chosen
  · fin_cases layer <;> exact shift
  · fin_cases layer <;> exact n
  · intro r hr;apply Eq.trans _ (treg r hr);fin_cases layer <;> cases r <;> first | exact False.elim (absurd hr (by unfold held;decide)) | exact sp'.symm | rfl
  · intro a ha;apply Eq.trans _ (f.mem a ha.1)
    fin_cases layer <;> first | exact frame20 v a ha.2.1 ha.2.2 | exact frame21 v a ha.2.1 ha.2.2 | exact frame22 v a ha.2.1 ha.2.2
end ShrincsGolfCandidate.Sparse2928.SignHtLeafStart
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLeafStart.run
