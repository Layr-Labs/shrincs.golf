import ShrincsGolfCandidate.Caps2833.KG.CohortHeaderCode
import ShrincsGolfCandidate.Caps2833.KeygenBoot

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.KG.Call
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KeygenBoot
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

shrincs_block bootPath := pathRun {} literalImage 0x1094#64 13 0x1000#64 SymState.init

def entered (sk : SecretKey) := bootPath.res.toState (KeygenState.start sk)

structure Ready (s : MachineState) (sk : SecretKey) : Prop where
  pc : s.pc=0x1094#64
  stack : s.getReg .x2=0xdfffd0#64
  caller : s.getReg .x1=0x1038#64
  result : s.getReg .x10=0xdfffd8#64
  route : s.getReg .x11=0#64
  top : s.getReg .x12=3#64
  site : s.getReg .x13=0#64
  skip : s.getReg .x14=0xffffffffffffffff#64
  saved : s.getMem 0xdffff8#64=0x100c#64
  low : s.getMem 0=sk.extractLsb' 0 64
  high : s.getMem 8=sk.extractLsb' 64 64

private theorem boot (s : MachineState) (sk : SecretKey) (pc : s.pc=0x1000#64)
    (lo : s.getMem 0=sk.extractLsb' 0 64) (hi : s.getMem 8=sk.extractLsb' 64 64) :
    Steps keygenImage s 12 12 (bootPath.res.toState s) ∧ Ready (bootPath.res.toState s) sk :=by
  have run := (pathRun_sound {} literalImage 0x1094#64 s 13 0x1000#64 SymState.init bootPath.res bootPath (by simp [bootPath.res])).1
  rw [←pc,SymState.init_toState,literal_eq] at run
  exact ⟨run,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,lo,hi⟩

theorem entry (sk : SecretKey) : Steps keygenImage (KeygenState.start sk) 12 12 (entered sk) ∧ Ready (entered sk) sk := by
  obtain ⟨pc,a,b⟩:=KeygenState.secret sk
  exact boot _ _ pc a b

private theorem away (s : MachineState) (a : Word) (different : a≠0xdffff8#64) :
    (bootPath.res.toState s).getMem a=s.getMem a :=by
  simp only [Result.toState_getMem,bootPath.res,memEval,Addr.eval,E.eval]
  change (if a=0xdffff8#64 then 0x100c#64 else s.getMem a)=_
  rw [if_neg different]

/-- The prologue's sole memory write is the saved return PC at the top of its 48-byte frame. -/
theorem memory (sk : SecretKey) (address : Word) (different : address≠0xdffff8#64) :
  (entered sk).getMem address=(KeygenState.start sk).getMem address := away _ _ different

#print axioms entry
end ShrincsGolfCandidate.Caps2833.KG.Call
