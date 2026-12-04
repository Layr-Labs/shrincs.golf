import ShrincsGolfCandidate.Bgs4.Machine.WidthInitControl
import ShrincsGolfCandidate.Bgs4.Machine.WidthInitColexCorrect
import ShrincsGolfCandidate.Bgs4.Machine.WidthInitFields
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def prepared (s : MachineState) := save.res.toState s
def start (s : MachineState) := state0.res.toState ((prepared s).setPC 0x28b0)
def pass4 (s : MachineState) := stage4.res.toState (start s)
def pass3 (s : MachineState) := stage3.res.toState (pass4 s)
def pass2 (s : MachineState) := stage2.res.toState (pass3 s)
def output (s : MachineState) := write.res.toState (pass2 s)
def invalid (s : MachineState) := bad.res.toState ((prepared s).setPC 0x29c0)
def retState (s : MachineState) := s.setPC (s.getReg .x1 &&& ~~~1#64)

theorem stage4_x12 (s : MachineState) : (stage4.res.toState s).getReg .x12 = s.getReg .x12 - amount4 (s.getReg .x12) (s.getReg .x30) := by rfl
theorem stage4_x14 (s : MachineState) : (stage4.res.toState s).getReg .x14 = bar4 (s.getReg .x12) (s.getReg .x13) := by rfl
theorem stage4_x13 (s : MachineState) : (stage4.res.toState s).getReg .x13 = 2 := by rfl
theorem stage4_x30 (s : MachineState) : (stage4.res.toState s).getReg .x30 = 0 := by rfl
theorem stage4_x5 (s : MachineState) : (stage4.res.toState s).getReg .x5 = s.getReg .x5 := by rfl
theorem stage3_x12 (s : MachineState) : (stage3.res.toState s).getReg .x12 = s.getReg .x12 - amount3 (s.getReg .x12) (s.getReg .x30) := by rfl
theorem stage3_x14 (s : MachineState) : (stage3.res.toState s).getReg .x14 = bar3 (s.getReg .x12) (s.getReg .x13) := by rfl
theorem stage3_x13 (s : MachineState) : (stage3.res.toState s).getReg .x13 = 1 := by rfl
theorem stage3_x30 (s : MachineState) : (stage3.res.toState s).getReg .x30 = 0 := by rfl
theorem stage3_x5 (s : MachineState) : (stage3.res.toState s).getReg .x5 = s.getReg .x5 ||| (((s.getReg .x14 - (bar3 (s.getReg .x12) (s.getReg .x13)))+18446744073709551615) <<< 12) := by rfl
theorem stage2_x5 (s : MachineState) : (stage2.res.toState s).getReg .x5 = ((s.getReg .x5 ||| (((s.getReg .x14 - (bar2 (s.getReg .x12) (s.getReg .x13)))+18446744073709551615) <<< 8)) ||| (((bar2 (s.getReg .x12) (s.getReg .x13)) - (s.getReg .x12 - amount2 (s.getReg .x12) (s.getReg .x30))+18446744073709551615) <<< 4)) ||| (s.getReg .x12 - amount2 (s.getReg .x12) (s.getReg .x30)) := by rfl


theorem inputRank (s : MachineState) : (prepared s).getReg .x12 = rankWord (s.getMem 3064) := rfl

theorem success_steps (other : Image) (matchCode : Matches other) (s : MachineState) (pc : s.pc=0x2834)
    (valid : (rankWord (s.getMem 3064)).ult 1820) :
    Steps other s 624 858 (retState (output s)) := by
  have first := save_in other matchCode s pc
  have branch := branch_in other matchCode (prepared s) rfl
  have hit : ((prepared s).getReg .x12).ult ((prepared s).getReg .x13) := valid
  rw [if_pos hit] at branch
  exact ((((((first.trans branch).trans (state0_in other matchCode _ rfl)).trans
    (stage4_in other matchCode _ rfl)).trans (stage3_in other matchCode _ rfl)).trans
    (stage2_in other matchCode _ rfl)).trans (write_in other matchCode _ rfl)).trans
    (ret_in other matchCode _ (.inl rfl))

theorem failure_steps (other : Image) (matchCode : Matches other) (s : MachineState) (pc : s.pc=0x2834)
    (invalidRank : ¬ (rankWord (s.getMem 3064)).ult 1820) :
    Steps other s 33 33 (retState (invalid s)) := by
  have first := save_in other matchCode s pc
  have branch := branch_in other matchCode (prepared s) rfl
  have miss : ¬ ((prepared s).getReg .x12).ult ((prepared s).getReg .x13) := invalidRank
  rw [if_neg miss] at branch
  exact ((first.trans branch).trans (bad_in other matchCode _ rfl)).trans (ret_in other matchCode _ (.inr rfl))

theorem success_return (s : MachineState) :
    (retState (output s)).pc = (s.getReg .x1 &&& ~~~1#64) ∧
    (retState (output s)).getReg .x2 = s.getReg .x2 ∧ (retState (output s)).getReg .x10=0 := ⟨rfl,rfl,rfl⟩
theorem failure_return (s : MachineState) :
    (retState (invalid s)).pc = (s.getReg .x1 &&& ~~~1#64) ∧
    (retState (invalid s)).getReg .x2 = s.getReg .x2 ∧ (retState (invalid s)).getReg .x10=1 := ⟨rfl,rfl,rfl⟩

theorem nibbles (s : MachineState) : (pass2 s).getReg .x5 = gaps (rankWord (s.getMem 3064)) := by
  let r := rankWord (s.getMem 3064)
  have rank : (start s).getReg .x12=r := rfl
  have initAmt : (start s).getReg .x30=0 := rfl
  have initBar : (start s).getReg .x13=3 := rfl
  have initAcc : (start s).getReg .x5=0 := rfl
  have q4 : (pass4 s).getReg .x12=step4 r := by rw [pass4,stage4_x12,rank,initAmt];rfl
  have b4 : (pass4 s).getReg .x14=bar4 r 3 := by rw [pass4,stage4_x14,rank,initBar]
  have q3 : (pass3 s).getReg .x12=step3 (step4 r) := by
    change (stage3.res.toState (pass4 s)).getReg .x12=_
    rw [stage3_x12,q4,show (pass4 s).getReg .x30=0 from rfl];rfl
  have b3 : (pass3 s).getReg .x14=bar3 (step4 r) 2 := by
    change (stage3.res.toState (pass4 s)).getReg .x14=_
    rw [stage3_x14,q4,show (pass4 s).getReg .x13=2 from rfl]
  have acc : (pass3 s).getReg .x5=0#64 ||| ((bar4 r 3-bar3 (step4 r) 2+18446744073709551615) <<< 12) := by
    change (stage3.res.toState (pass4 s)).getReg .x5=_
    rw [stage3_x5,show (pass4 s).getReg .x5=0#64 from rfl,b4,q4,show (pass4 s).getReg .x13=2 from rfl]
  change (stage2.res.toState (pass3 s)).getReg .x5=gaps r
  rw [stage2_x5,acc,b3,q3,show (pass3 s).getReg .x13=1 from rfl,show (pass3 s).getReg .x30=0 from rfl]
  rfl

end ShrincsGolfCandidate.Bgs4.Machine.WidthInit
