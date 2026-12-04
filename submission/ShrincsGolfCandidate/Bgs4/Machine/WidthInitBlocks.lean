import ShrincsGolfCandidate.Bgs4.Machine.WidthInitImage
import ShrincsGolfCandidate.Bgs4.Machine.RvTactic
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000
theorem fromBlock {cfg : Config} {image : Image} {stop pc : Word} {fuel : Nat} {res : Result}
    (h : pathRun cfg image stop fuel pc SymState.init=some res) (s : MachineState) (hp : s.pc=pc)
    (valid : ∀ o ∈ res.st.obl, o.holds s) : Steps image s res.steps res.cycles (res.toState s) := by
  have t := (pathRun_sound cfg image stop s fuel pc SymState.init res h valid).1
  rwa [←hp,SymState.init_toState] at t


shrincs_block save := pathRun {noAlias:=true} image 0x28ac 31 0x2834 SymState.init
theorem save_steps (s : MachineState) (pc : s.pc=0x2834) : Steps image s 30 30 (save.res.toState s) :=
  fromBlock save s pc (by simp [save.res,Oblig.holds,Addr.eval])

shrincs_block state0 := pathRun {noAlias:=true} image 0x28bc 4 0x28b0 SymState.init
theorem state0_steps (s : MachineState) (pc : s.pc=0x28b0) : Steps image s 3 3 (state0.res.toState s) :=
  fromBlock state0 s pc (by simp [state0.res,Oblig.holds,Addr.eval])

shrincs_block stage4 := pathRun {noAlias:=true} image 0x28d4 182 0x28bc SymState.init
theorem stage4_steps (s : MachineState) (pc : s.pc=0x28bc) : Steps image s 181 259 (stage4.res.toState s) :=
  fromBlock stage4 s pc (by simp [stage4.res,Oblig.holds,Addr.eval])

shrincs_block stage3 := pathRun {noAlias:=true} image 0x28fc 186 0x28d4 SymState.init
theorem stage3_steps (s : MachineState) (pc : s.pc=0x28d4) : Steps image s 185 263 (stage3.res.toState s) :=
  fromBlock stage3 s pc (by simp [stage3.res,Oblig.holds,Addr.eval])

shrincs_block stage2 := pathRun {noAlias:=true} image 0x2930 189 0x28fc SymState.init
theorem stage2_steps (s : MachineState) (pc : s.pc=0x28fc) : Steps image s 188 266 (stage2.res.toState s) :=
  fromBlock stage2 s pc (by simp [stage2.res,Oblig.holds,Addr.eval])

shrincs_block write := pathRun {noAlias:=true} image 0x29bc 36 0x2930 SymState.init
theorem write_steps (s : MachineState) (pc : s.pc=0x2930) : Steps image s 35 35 (write.res.toState s) :=
  fromBlock write s pc (by simp [write.res,Oblig.holds,Addr.eval])

shrincs_block bad := pathRun {noAlias:=true} image 0x29c4 2 0x29c0 SymState.init
theorem bad_steps (s : MachineState) (pc : s.pc=0x29c0) : Steps image s 1 1 (bad.res.toState s) :=
  fromBlock bad s pc (by simp [bad.res,Oblig.holds,Addr.eval])
end ShrincsGolfCandidate.Bgs4.Machine.WidthInit
