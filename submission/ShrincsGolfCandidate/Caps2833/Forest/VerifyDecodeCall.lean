import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.Verify.Code

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifyDecodeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def callWords : List (BitVec 32) := [0x0a013503#32, 0x09813583#32, 0x0ea13023#32, 0x09013503#32, 0x0cb13c23#32, 0x08813583#32, 0x001b0937#32, 0x0ca13823#32, 0x0d89049b#32, 0x0cb13423#32, 0x0c810513#32, 0x00000097#32, 0xe18080e7#32]
theorem callCode : CodeAt verifyImage 0x2ad0#64 callWords :=
  Verify.Code.codeAt 1716 callWords (by decide) (by decide +kernel)
shrincs_block callSym := symRun {noAlias:=true} callWords 0x2ad0#64 14
abbrev callState (s : MachineState) := callSym.res.toState s

def headerWords : List (BitVec 32) := [0xf9010113#32, 0x06113423#32, 0x06813023#32, 0x02210413#32, 0x00810593#32, 0x00001097#32, 0x86c080e7#32]
theorem headerCode : CodeAt verifyImage 0x2914#64 headerWords :=
  Verify.Code.codeAt 1605 headerWords (by decide) (by decide +kernel)
shrincs_block headerSym := symRun {noAlias:=true} headerWords 0x2914#64 8
abbrev headerState (s : MachineState) := headerSym.res.toState s

theorem call (s : MachineState) (pc : s.pc=0x2ad0#64) (sp : s.getReg .x2=0xdffe90#64)
    (ans : BitVec 256) (raw : s.getMem 0xdfff18#64=ans.extractLsb' 0 64 ∧ s.getMem 0xdfff20#64=ans.extractLsb' 64 64 ∧ s.getMem 0xdfff28#64=ans.extractLsb' 128 64 ∧ s.getMem 0xdfff30#64=ans.extractLsb' 192 64) :
    let t:=callState s
    Steps verifyImage s 13 13 t ∧ t.pc=0x2914#64 ∧
    t.getReg .x1=0x2b04#64 ∧ t.getReg .x2=0xdffe90#64 ∧ t.getReg .x10=0xdfff58#64 ∧
    t.getMem 0xdfff58#64=ans.extractLsb' 0 64 ∧ t.getMem 0xdfff60#64=ans.extractLsb' 64 64 ∧ t.getMem 0xdfff68#64=ans.extractLsb' 128 64 ∧ t.getMem 0xdfff70#64=ans.extractLsb' 192 64 := by
  obtain ⟨a,b,c,d⟩:=raw
  refine ⟨?_,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · apply symRun_sound callSym callCode s pc
    exact stackValid_sound s _ sp _ (by decide +kernel)
  · exact sp
  · simp [callState,Result.toState,SymState.toState_getReg,callSym.res,RegFile.get,E.eval,BinOp.eval,sp]
  all_goals simp [callState,Result.toState,SymState.toState_getMem,callSym.res,memEval,Addr.eval,E.eval,BinOp.eval,sp,a,b,c,d]

theorem header (s : MachineState) (pc : s.pc=0x2914#64) (sp : s.getReg .x2=0xdffe90#64) :
    let t:=headerState s
    Steps verifyImage s 7 7 t ∧ t.pc=0x3194#64 ∧ t.getReg .x1=0x2930#64 ∧
    t.getReg .x2=0xdffe20#64 ∧ t.getReg .x11=0xdffe28#64 ∧ t.getReg .x10=s.getReg .x10 ∧
    MemEqOutside [(0xdffe80,0xdffe90)] s t := by
  refine ⟨?_,rfl,rfl,?_,?_,rfl,?_⟩
  · apply symRun_sound headerSym headerCode s pc
    exact stackValid_sound s _ sp _ (by decide +kernel)
  · simp [headerState,Result.toState,SymState.toState_getReg,headerSym.res,RegFile.get,E.eval,BinOp.eval,sp]
  · simp [headerState,Result.toState,SymState.toState_getReg,headerSym.res,RegFile.get,E.eval,BinOp.eval,sp]
  · exact stack_frame s headerSym.res.st _ _ sp _ _ (by decide +kernel)
#print axioms call
#print axioms header
end ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifyDecodeCall
