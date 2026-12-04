import ShrincsGolfCandidate.V3.RvCommon
namespace ShrincsGolfCandidate.V3.Compact2941.SignClose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv

def outputAt {α : Type} (read : MachineState → α) (success : Word) (t : MachineState) : Option α → Prop
  | some b => t.pc=success ∧ read t=b
  | none => t.pc=0x12a4

theorem finish {α β : Type} {image : Image} (getA : MachineState → α) (getB : MachineState → β)
    (f : α → β) (s : MachineState) (v : Option α)
    (emit : ∀ t : MachineState, t.pc=0x2394 →
      ∃ k c u, k≤10 ∧ c≤20 ∧ Steps image t k c u ∧ u.pc=0x1298 ∧ getB u=f (getA t))
    (ready : ∃ k c t, k≤1000 ∧ c≤2000 ∧ Steps image s k c t ∧
      outputAt getA 0x2394 t v) :
    ∃ k c t, k≤1010 ∧ c≤2020 ∧ Steps image s k c t ∧
      outputAt getB 0x1298 t (v.map f) := by
  obtain ⟨k,c,t,hk,hc,run,done⟩:=ready
  cases v with
  | none => exact ⟨k,c,t,hk.trans (by decide),hc.trans (by decide),run,done⟩
  | some b =>
    obtain ⟨pc,buf⟩:=done
    obtain ⟨j,d,u,hj,hd,last,next,output⟩:=emit t pc
    exact ⟨_,_,u,Nat.add_le_add hk hj,Nat.add_le_add hc hd,run.trans last,next,output.trans (congrArg f buf)⟩

end ShrincsGolfCandidate.V3.Compact2941.SignClose
