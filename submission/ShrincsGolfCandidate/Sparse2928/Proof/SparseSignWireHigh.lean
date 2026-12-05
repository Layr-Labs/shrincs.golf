import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireHigh
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireBit
namespace ShrincsGolfCandidate.Sparse2928.SignWireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
abbrev W (n : Nat) : Word := BitVec.ofNat 64 n
def count := VerifyWireHigh.count
def writtenBit (i : Nat) := 23168+count i
def flags (i : Fin 180) : SymState :=
  pin (pin (pin (pin (pin (pin (pin (pin (pin (pin (pin SymState.init
    .x8 0xfff270) .x10 (W (writtenBit i.val))) .x11 (W i.val)) .x12 (W i.val))
    .x13 (W (0xffe188+24*i.val))) .x15 ((BitVec.ofNat 32 (i.val+2^32-90)).signExtend 64))
    .x16 59) .x17 54) .x6 90) .x7 120) .x28 152
def block (i : Fin 180) := pathRun {} Images.signImage 0x2b44 36 0x2bdc (flags i)

def source (i : Fin 180) : E := .ld (.c (W (0xffe188+24*i.val)))
def change (i : Fin 180) : SymMem := if (Wire.lane i).isSome then
  [(⟨none,SignWireBit.addr (writtenBit i.val)⟩,SignWireBit.expr (writtenBit i.val) (source i))] else []

def sameMem : SymMem → SymMem → Bool
  | [],[] => true
  | (a,x)::as_,(b,y)::bs_ => Addr.beq a b && E.beq x y && sameMem as_ bs_
  | _,_ => false
theorem sameMem_eq {a b : SymMem} (h:sameMem a b=true) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      rw [sameMem] at h;simp only [Bool.and_eq_true] at h
      exact congrArg₂ List.cons (Prod.ext (Addr.beq_eq h.1.1) (E.beq_eq h.1.2)) (ih h.2)

def preserved : List Reg := [.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28]
def expected (i : Fin 180) (r : Result) := E.beq r.pc (.c 0x2b44) && sameMem r.st.mem (change i) &&
    r.st.obl.isEmpty && decide (r.steps≤34 ∧ r.cycles≤34) &&
    E.beq (r.st.regs.get .x10) (.c (W (writtenBit (i.val+1)))) &&
    preserved.all (fun q => E.beq (r.st.regs.get q) ((flags i).regs.get q))
def passes (i : Fin 180) := (block i).any (expected i)
private theorem checked0 : ∀ j : Fin 15, passes ⟨j.val+0,by omega⟩=true := by decide +kernel
private theorem checked15 : ∀ j : Fin 15, passes ⟨j.val+15,by omega⟩=true := by decide +kernel
private theorem checked30 : ∀ j : Fin 15, passes ⟨j.val+30,by omega⟩=true := by decide +kernel
private theorem checked45 : ∀ j : Fin 15, passes ⟨j.val+45,by omega⟩=true := by decide +kernel
private theorem checked60 : ∀ j : Fin 15, passes ⟨j.val+60,by omega⟩=true := by decide +kernel
private theorem checked75 : ∀ j : Fin 15, passes ⟨j.val+75,by omega⟩=true := by decide +kernel
private theorem checked90 : ∀ j : Fin 15, passes ⟨j.val+90,by omega⟩=true := by decide +kernel
private theorem checked105 : ∀ j : Fin 15, passes ⟨j.val+105,by omega⟩=true := by decide +kernel
private theorem checked120 : ∀ j : Fin 15, passes ⟨j.val+120,by omega⟩=true := by decide +kernel
private theorem checked135 : ∀ j : Fin 15, passes ⟨j.val+135,by omega⟩=true := by decide +kernel
private theorem checked150 : ∀ j : Fin 15, passes ⟨j.val+150,by omega⟩=true := by decide +kernel
private theorem checked165 : ∀ j : Fin 15, passes ⟨j.val+165,by omega⟩=true := by decide +kernel

theorem checked (i : Fin 180) : passes i=true := by
  have bounds : (0 ≤ (i.val : Nat) ∧ (i.val : Nat) < 15) ∨ (15 ≤ (i.val : Nat) ∧ (i.val : Nat) < 30) ∨ (30 ≤ (i.val : Nat) ∧ (i.val : Nat) < 45) ∨ (45 ≤ (i.val : Nat) ∧ (i.val : Nat) < 60) ∨ (60 ≤ (i.val : Nat) ∧ (i.val : Nat) < 75) ∨ (75 ≤ (i.val : Nat) ∧ (i.val : Nat) < 90) ∨ (90 ≤ (i.val : Nat) ∧ (i.val : Nat) < 105) ∨ (105 ≤ (i.val : Nat) ∧ (i.val : Nat) < 120) ∨ (120 ≤ (i.val : Nat) ∧ (i.val : Nat) < 135) ∨ (135 ≤ (i.val : Nat) ∧ (i.val : Nat) < 150) ∨ (150 ≤ (i.val : Nat) ∧ (i.val : Nat) < 165) ∨ (165 ≤ (i.val : Nat) ∧ (i.val : Nat) < 180) := by omega
  rcases bounds with bound|bound|bound|bound|bound|bound|bound|bound|bound|bound|bound|bound
  · let j : Fin 15:=⟨i.val-0,by omega⟩
    have eq : i=⟨j.val+0,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked0 j)
  · let j : Fin 15:=⟨i.val-15,by omega⟩
    have eq : i=⟨j.val+15,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked15 j)
  · let j : Fin 15:=⟨i.val-30,by omega⟩
    have eq : i=⟨j.val+30,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked30 j)
  · let j : Fin 15:=⟨i.val-45,by omega⟩
    have eq : i=⟨j.val+45,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked45 j)
  · let j : Fin 15:=⟨i.val-60,by omega⟩
    have eq : i=⟨j.val+60,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked60 j)
  · let j : Fin 15:=⟨i.val-75,by omega⟩
    have eq : i=⟨j.val+75,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked75 j)
  · let j : Fin 15:=⟨i.val-90,by omega⟩
    have eq : i=⟨j.val+90,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked90 j)
  · let j : Fin 15:=⟨i.val-105,by omega⟩
    have eq : i=⟨j.val+105,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked105 j)
  · let j : Fin 15:=⟨i.val-120,by omega⟩
    have eq : i=⟨j.val+120,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked120 j)
  · let j : Fin 15:=⟨i.val-135,by omega⟩
    have eq : i=⟨j.val+135,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked135 j)
  · let j : Fin 15:=⟨i.val-150,by omega⟩
    have eq : i=⟨j.val+150,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked150 j)
  · let j : Fin 15:=⟨i.val-165,by omega⟩
    have eq : i=⟨j.val+165,by omega⟩:=Fin.ext (by dsimp [j] <;> omega)
    exact (congrArg passes eq).trans (checked165 j)


structure Input (s : MachineState) (i : Fin 180) : Prop where
  pc : s.pc=0x2bdc
  regs (r : Reg) : ((flags i).regs.get r).eval s=s.getReg r
private theorem entry (s : MachineState) (i : Fin 180) (h : Input s i) : (flags i).toState s 0x2bdc=s := by
  apply pin_entry (r:=.x28) ?_ (h.regs .x28).symm
  apply pin_entry (r:=.x7) ?_ (h.regs .x7).symm
  apply pin_entry (r:=.x6) ?_ (h.regs .x6).symm
  apply pin_entry (r:=.x17) ?_ (h.regs .x17).symm
  apply pin_entry (r:=.x16) ?_ (h.regs .x16).symm
  apply pin_entry (r:=.x15) ?_ (h.regs .x15).symm
  apply pin_entry (r:=.x13) ?_ (h.regs .x13).symm
  apply pin_entry (r:=.x12) ?_ (h.regs .x12).symm
  apply pin_entry (r:=.x11) ?_ (h.regs .x11).symm
  apply pin_entry (r:=.x10) ?_ (h.regs .x10).symm
  apply pin_entry (r:=.x8) ?_ (h.regs .x8).symm
  exact init_entry s h.pc
def memory (s : MachineState) (i : Fin 180) :=
  if (Wire.lane i).isSome then SignWireBit.ram s.mem (writtenBit i.val) ((source i).eval s) else s.mem
structure Output (s t : MachineState) (i : Fin 180) : Prop where
  pc : t.pc=0x2b44
  cursor : t.getReg .x10=W (writtenBit (i.val+1))
  regs (r : Reg) (hr:r∈preserved) : t.getReg r=s.getReg r
  mem : t.mem=memory s i
theorem run (s : MachineState) (i : Fin 180) (h : Input s i) :
    ∃ k c t,Steps Images.signImage s k c t ∧ k≤34 ∧ c≤34 ∧ Output s t i := by
  obtain ⟨r,hr,ins⟩:=(Option.any_eq_true _ _).mp (checked i)
  simp only [expected,Bool.and_eq_true_iff,decide_eq_true_eq,List.isEmpty_iff,List.all_eq_true] at ins
  obtain ⟨⟨⟨⟨⟨pc,mem⟩,obl⟩,⟨hk,hc⟩⟩,cur⟩,regs⟩:=ins
  have valid : r.obligs s := by rw [Result.obligs,obl];trivial
  refine ⟨_,_,_,path_steps hr valid (entry s i h),hk,hc,?_,?_,?_,?_⟩
  · change r.pc.eval s=_;rw [E.beq_eq pc];rfl
  · change (r.st.regs.get .x10).eval s=_;rw [E.beq_eq cur];rfl
  · intro q hq;rw [Result.toState_getReg,E.beq_eq (regs q hq),h.regs]
  · funext a
    change memEval s r.st.mem a=_
    rw [sameMem_eq mem]
    unfold change memory
    split
    next yes =>
      change (if a=SignWireBit.addr _ then _ else _)=_
      unfold SignWireBit.ram
      split
      next ea => rw [SignWireBit.eval,ea];rfl
      next => rfl
    next => rfl
end ShrincsGolfCandidate.Sparse2928.SignWireHigh
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireHigh.run
