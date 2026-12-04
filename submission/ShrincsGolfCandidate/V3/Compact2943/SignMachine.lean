import ShrincsGolfCandidate.V3.Compact2943.SignImage
import ShrincsGolfCandidate.V3.Compact2943.SignArithModel

namespace ShrincsGolfCandidate.V3.Compact2943.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option Elab.async false

shrincs_block dispatch := pathRun {} SignImage.image 0x2220 2 0x2168 SymState.init
shrincs_block guard := symRunAux {} (SignImage.code.drop 1160) 0x2220 36 SymState.init
shrincs_block accept := symRunAux {} (SignImage.code.drop 1195) 0x22ac 69 guard.res.st
shrincs_block refuse := symRunAux {} (SignImage.code.drop 1264) 0x23c0 1 guard.res.st

def guardValue (s : MachineState) := sum (s.getMem 0x23e0) (s.getMem 0x23e8) (s.getMem 0x23f0) (s.getMem 0x23f8)
def rankValue (s : MachineState) := mixed (s.getMem 0x23e0) (s.getMem 0x23e8) (s.getMem 0x23f0) (s.getMem 0x23f8)

theorem branchPc (s : MachineState) : (guard.res.toState s).pc =
    if BitVec.ult 15 (guardValue s) then 0x23c0 else 0x22ac := rfl

theorem before (s : MachineState) (pc : s.pc=0x2168) :
    Steps SignImage.image s (dispatch.res.steps + guard.res.steps)
      (dispatch.res.cycles + guard.res.cycles) (guard.res.toState s) := by
  have d := path_steps dispatch (s:=s) trivial (init_entry s pc)
  have g := (symRunAux_sound {} SignImage.image s _ _ _ _ _ guard
    (codeAt_drop SignImage.image 0x2220 1160 rfl (by decide)) (by simp [guard.res])).1
  exact d.trans g

theorem success (s : MachineState) (pc : s.pc=0x2168)
    (ok : BitVec.ult 15 (guardValue s)=false) :
    Steps SignImage.image s (dispatch.res.steps+guard.res.steps+accept.res.steps)
      (dispatch.res.cycles+guard.res.cycles+accept.res.cycles) (accept.res.toState s) := by
  have g := before s pc
  have a := (symRunAux_sound {} SignImage.image s _ _ _ _ _ accept
    (codeAt_drop SignImage.image 0x22ac 1195 rfl (by decide))
    (by simp [accept.res])).1
  have eq : guard.res.toState s = guard.res.st.toState s 0x22ac := by
    change guard.res.st.toState s (guard.res.toState s).pc = _
    rw [branchPc,ok]; rfl
  rw [eq] at g
  exact g.trans a

theorem failure (s : MachineState) (pc : s.pc=0x2168)
    (bad : BitVec.ult 15 (guardValue s)=true) :
    Steps SignImage.image s (dispatch.res.steps+guard.res.steps+refuse.res.steps)
      (dispatch.res.cycles+guard.res.cycles+refuse.res.cycles) (refuse.res.toState s) := by
  have g := before s pc
  have a := (symRunAux_sound {} SignImage.image s _ _ _ _ _ refuse
    (codeAt_drop SignImage.image 0x23c0 1264 rfl (by decide))
    (by simp [refuse.res])).1
  have eq : guard.res.toState s = guard.res.st.toState s 0x23c0 := by
    change guard.res.st.toState s (guard.res.toState s).pc = _
    rw [branchPc,bad]; rfl
  rw [eq] at g
  exact g.trans a

theorem word0 (s : MachineState) : (accept.res.toState s).getMem 0xbe0 =
    s.getMem 0x2410 ||| (s.getMem 0x2420 <<< 21) ||| (s.getMem 0x2418 <<< 41) ||| (s.getMem 0x2428 <<< 63) := rfl
theorem word1 (s : MachineState) : (accept.res.toState s).getMem 0xbe8 =
    (s.getMem 0x2428 >>> 1) ||| (s.getMem 0x2408 <<< 21) := rfl
theorem word2 (s : MachineState) : (accept.res.toState s).getMem 0xbf0 =
    (s.getMem 0x2408 >>> 43) ||| ((s.getMem 0x2400 >>> 3) <<< 12) |||
    (low (s.getMem 0x23e0) <<< 34) ||| (low (s.getMem 0x23e8) <<< 47) ||| (low (s.getMem 0x23f0) <<< 60) := rfl
theorem word3 (s : MachineState) : (accept.res.toState s).getMem 0xbf8 =
    (low (s.getMem 0x23f0) >>> 4) ||| (low (s.getMem 0x23f8) <<< 9) ||| (rankValue s <<< 22) := rfl
end ShrincsGolfCandidate.V3.Compact2943.SignMachine
