import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireLane
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon VerifyWireLane
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

def count (i : Nat) := min i 54+min (i-60) 21+min (i-90) 21+min (i-120) 22+min (i-152) 20
def cursor (i : Nat) : Word := BitVec.ofNat 64 (23168+count i)
theorem cursor_lane : ∀ i : Fin 180, (Wire.lane i).map Fin.val=(if (Wire.lane i).isSome then some (count i.val) else none) := by decide +kernel

def setup (i : Fin 180) := pin (pin (flags i) .x9 80) .x10 (cursor i.val)
def code (i : Fin 180) := pathRun {} Images.verifyImage 0x2430 25 0x2504 (setup i)
def expr (i : Fin 180) : E :=
  match Wire.lane i with
  | none => .c 0
  | some j =>
    let k:=23168+j.val
    let addr:=BitVec.ofNat 64 (80+(k/64)*8)
    .bin .and (.bin (.w .srl) (.un (.ld .bu ((k/8)%8)) (.ld (.c addr))) (.c (BitVec.ofNat 64 (k%8)))) (.c 1)
def stable := VerifyWireLane.preserved.erase .x10

def expected (i : Fin 180) (r : Result) : Bool :=
  E.beq r.pc (.c 0x2430) && r.st.mem.isEmpty && r.st.obl.isEmpty && decide (r.steps≤24 ∧ r.cycles≤24) &&
    E.beq (r.st.regs.get .x30) (expr i) && E.beq (r.st.regs.get .x10) (.c (cursor (i.val+1))) &&
    stable.all (fun q=> E.beq (r.st.regs.get q) ((setup i).regs.get q))

def passes (i : Fin 180) := (code i).any (expected i)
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
  pc : s.pc=0x2504
  regs (r : Reg) : ((setup i).regs.get r).eval s=s.getReg r

private theorem entry (s : MachineState) (i : Fin 180) (hin : Input s i) : (setup i).toState s 0x2504=s := by
  apply pin_entry (r:=.x10) ?_ (hin.regs .x10).symm
  apply pin_entry (r:=.x9) ?_ (hin.regs .x9).symm
  apply pin_entry (r:=.x29) ?_ (hin.regs .x29).symm
  apply pin_entry (r:=.x28) ?_ (hin.regs .x28).symm
  apply pin_entry (r:=.x7) ?_ (hin.regs .x7).symm
  apply pin_entry (r:=.x5) ?_ (hin.regs .x5).symm
  apply pin_entry (r:=.x17) ?_ (hin.regs .x17).symm
  apply pin_entry (r:=.x16) ?_ (hin.regs .x16).symm
  apply pin_entry (r:=.x13) ?_ (hin.regs .x13).symm
  apply pin_entry (r:=.x12) ?_ (hin.regs .x12).symm
  exact init_entry s hin.pc

structure Output (s t : MachineState) (i : Fin 180) : Prop where
  pc : t.pc=0x2430
  top : t.getReg .x30=(expr i).eval s
  cursor : t.getReg .x10=VerifyWireHigh.cursor (i.val+1)
  regs (q : Reg) (hq : q∈stable) : t.getReg q=s.getReg q
  mem (a : Word) : t.getMem a=s.getMem a

theorem run (s : MachineState) (i : Fin 180) (hin : Input s i) :
    ∃ k c t,Steps Images.verifyImage s k c t ∧ k≤24 ∧ c≤24 ∧ Output s t i := by
  obtain ⟨r,hr,ins⟩:=(Option.any_eq_true _ _).mp (checked i)
  simp only [expected,Bool.and_eq_true_iff,decide_eq_true_eq,List.isEmpty_iff,List.all_eq_true] at ins
  obtain ⟨⟨⟨⟨⟨⟨pc,mem⟩,obl⟩,⟨hk,hc⟩⟩,top⟩,curr⟩,regs⟩:=ins
  have valid : r.obligs s := by rw [Result.obligs,obl];trivial
  refine ⟨_,_,_,path_steps hr valid (entry s i hin),hk,hc,?_,?_,?_,?_,?_⟩
  · change r.pc.eval s=_;rw [E.beq_eq pc];rfl
  · change (r.st.regs.get .x30).eval s=_;rw [E.beq_eq top]
  · change (r.st.regs.get .x10).eval s=_;rw [E.beq_eq curr];rfl
  · intro q hq;rw [Result.toState_getReg,E.beq_eq (regs q hq),hin.regs]
  · intro a;change memEval s r.st.mem a=_;rw [mem];rfl

end ShrincsGolfCandidate.Sparse2928.VerifyWireHigh
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWireHigh.run
