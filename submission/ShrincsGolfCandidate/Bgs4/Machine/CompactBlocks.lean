import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Machine.RvTactic
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Images
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

theorem fromBlock {cfg : Config} {image : Image} {stop pc : Word} {fuel : Nat} {res : Result}
    (h : pathRun cfg image stop fuel pc SymState.init=some res) (s : MachineState) (hp : s.pc=pc)
    (valid : ∀ o ∈ res.st.obl, o.holds s) : Steps image s res.steps res.cycles (res.toState s) := by
  have t := (pathRun_sound cfg image stop s fuel pc SymState.init res h valid).1
  rwa [←hp,SymState.init_toState] at t

shrincs_block sg := pathRun {noAlias:=true} signImage 0x13c8 77 0x224c SymState.init
theorem sg_steps (s : MachineState) (pc : s.pc=0x224c) (valid : ∀ o ∈ sg.res.st.obl, o.holds s) : Steps signImage s 76 100 (sg.res.toState s) := (fromBlock sg s pc valid)
shrincs_block vr0 := pathRun {noAlias:=true} verifyImage 0x1e54 18 0x1e10 SymState.init
theorem vr0_steps (s : MachineState) (pc : s.pc=0x1e10) (valid : ∀ o ∈ vr0.res.st.obl, o.holds s) : Steps verifyImage s 17 17 (vr0.res.toState s) := (fromBlock vr0 s pc valid)
shrincs_block vr1 := pathRun {noAlias:=true} verifyImage 0x1f9c 83 0x1e54 SymState.init
theorem vr1_steps (s : MachineState) (pc : s.pc=0x1e54) (valid : ∀ o ∈ vr1.res.st.obl, o.holds s) : Steps verifyImage s 82 82 (vr1.res.toState s) := (fromBlock vr1 s pc valid)
shrincs_block vr2 := pathRun {noAlias:=true} verifyImage 0x20f4 87 0x1f9c SymState.init
theorem vr2_steps (s : MachineState) (pc : s.pc=0x1f9c) (valid : ∀ o ∈ vr2.res.st.obl, o.holds s) : Steps verifyImage s 86 86 (vr2.res.toState s) := (fromBlock vr2 s pc valid)
shrincs_block vr3 := pathRun {noAlias:=true} verifyImage 0x2258 90 0x20f4 SymState.init
theorem vr3_steps (s : MachineState) (pc : s.pc=0x20f4) (valid : ∀ o ∈ vr3.res.st.obl, o.holds s) : Steps verifyImage s 89 89 (vr3.res.toState s) := (fromBlock vr3 s pc valid)
shrincs_block vr4 := pathRun {noAlias:=true} verifyImage 0x100c 42 0x2258 SymState.init
theorem vr4_steps (s : MachineState) (pc : s.pc=0x2258) (valid : ∀ o ∈ vr4.res.st.obl, o.holds s) : Steps verifyImage s 41 41 (vr4.res.toState s) := (fromBlock vr4 s pc valid)
end ShrincsGolfCandidate.Bgs4.Machine.CompactBlocks
