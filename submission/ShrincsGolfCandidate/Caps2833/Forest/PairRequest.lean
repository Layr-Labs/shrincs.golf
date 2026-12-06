import ShrincsGolfCandidate.Caps2833.Forest.Packing
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Child0

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.PairRequest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def words : List (BitVec 32) := [0x0ce13423#32, 0x0004b703#32, 0x0ce13823#32, 0x0c513c23#32, 0x0f313023#32, 0x0eb13423#32, 0x0ec13823#32, 0x0e713c23#32, 0x10a13023#32, 0x0c810513#32, 0x04000593#32, 0x04810613#32, 0x00000293#32]
theorem code : CodeAt verifyImage 0x2dc8#64 words :=
  Verify.Code.codeAt 1906 words (by decide) (by decide +kernel)
shrincs_block machine := symRun {noAlias:=true} words 0x2dc8#64 14
abbrev ready (s : MachineState) := machine.res.toState s

theorem steps (s : MachineState) (pc : s.pc=0x2dc8#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) : Steps verifyImage s 13 13 (ready s) := by
  apply symRun_sound machine code s pc
  simp [Result.obligs,machine.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,ptr,forestSp] <;> decide

theorem regs (s : MachineState) (sp : s.getReg .x2=forestSp) :
    (ready s).pc=0x2dfc#64 ∧ (ready s).getReg .x5=0#64 ∧ (ready s).getReg .x10=hmsgSrc ∧
    (ready s).getReg .x11=64#64 ∧ (ready s).getReg .x12=0xdffed8#64 := by
  simp [ready,Result.toState,SymState.toState_getReg,SymState.toState_pc,machine.res,RegFile.get,E.eval,BinOp.eval,sp,forestSp,hmsgSrc]

theorem run (s : MachineState) (pc : s.pc=0x2dc8#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) (pos tag x y : Nat)
    (hpos : s.getMem 0x1b00d8#64=BitVec.ofNat 64 pos)
    (htag : s.getReg .x14=BitVec.ofNat 64 tag)
    (hx0 : s.getReg .x5=nodeLo x)
    (hx1 : s.getReg .x19=nodeMiddle x false)
    (hx2 : s.getReg .x7=nodeHigh x false)
    (hy0 : s.getReg .x11=nodeLo y)
    (hy1 : s.getReg .x12=nodeMiddle y false)
    (hy2 : s.getReg .x10=nodeHigh y false) :
    SimRun verifyImage s (qQuery (nodeQuery pos tag x y false)) 14
      (fun t ans c=>t=writeHash (ready s) ans ∧ c=⟨14,13+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨rpc,zero,source,len,target⟩:=regs s sp
  have fetching : fetch verifyImage (ready s)=some (.base .ECALL) :=
    (CodeAt.fetch (Verify.Code.codeAt 1919 [0x73#32] (by decide) (by decide +kernel)) _ rpc).trans rfl
  have valid:=hashArgumentsValid_of (ready s) hmsgSrc 0xdffed8#64 1 source len target
    (by decide) (by decide) (by decide) (by decide) (by decide)
  apply node_query_run (steps s pc sp ptr) fetching zero valid pos tag x y false source len (by decide) (by decide)
  constructor <;> simp [ready,Result.toState,SymState.toState_getMem,machine.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,ptr,forestSp,hmsgSrc,hpos,htag,hx0,hx1,hx2,hy0,hy1,hy2,nodeLo,nodeMiddle,nodeHigh] <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.PairRequest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingRequest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def words : List (BitVec 32) := [0x0d313423#32, 0x0004b283#32, 0x0c513823#32, 0x0cb13c23#32, 0x0ec13023#32, 0x0e013423#32, 0x0e013823#32, 0x0ea13c23#32, 0x10013023#32, 0x0c810513#32, 0x04000593#32, 0x0a810613#32, 0x00000293#32]
theorem code : CodeAt verifyImage 0x2f28#64 words :=
  Verify.Code.codeAt 1994 words (by decide) (by decide +kernel)
shrincs_block machine := symRun {noAlias:=true} words 0x2f28#64 14
abbrev ready (s : MachineState) := machine.res.toState s

theorem steps (s : MachineState) (pc : s.pc=0x2f28#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) : Steps verifyImage s 13 13 (ready s) := by
  apply symRun_sound machine code s pc
  simp [Result.obligs,machine.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,ptr,forestSp] <;> decide

theorem regs (s : MachineState) (sp : s.getReg .x2=forestSp) :
    (ready s).pc=0x2f5c#64 ∧ (ready s).getReg .x5=0#64 ∧ (ready s).getReg .x10=hmsgSrc ∧
    (ready s).getReg .x11=64#64 ∧ (ready s).getReg .x12=0xdfff38#64 := by
  simp [ready,Result.toState,SymState.toState_getReg,SymState.toState_pc,machine.res,RegFile.get,E.eval,BinOp.eval,sp,forestSp,hmsgSrc]

theorem run (s : MachineState) (pc : s.pc=0x2f28#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) (pos tag x : Nat)
    (hpos : s.getMem 0x1b00d8#64=BitVec.ofNat 64 pos)
    (htag : s.getReg .x19=BitVec.ofNat 64 tag)
    (hx0 : s.getReg .x11=nodeLo x)
    (hx1 : s.getReg .x12=nodeMiddle x false)
    (hx2 : s.getReg .x10=nodeHigh x false) :
    SimRun verifyImage s (qQuery (nodeQuery pos tag x 0 false)) 14
      (fun t ans c=>t=writeHash (ready s) ans ∧ c=⟨14,13+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨rpc,zero,source,len,target⟩:=regs s sp
  have fetching : fetch verifyImage (ready s)=some (.base .ECALL) :=
    (CodeAt.fetch (Verify.Code.codeAt 2007 [0x73#32] (by decide) (by decide +kernel)) _ rpc).trans rfl
  have valid:=hashArgumentsValid_of (ready s) hmsgSrc 0xdfff38#64 1 source len target
    (by decide) (by decide) (by decide) (by decide) (by decide)
  apply node_query_run (steps s pc sp ptr) fetching zero valid pos tag x 0 false source len (by decide) (by decide)
  constructor <;> simp [ready,Result.toState,SymState.toState_getMem,machine.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,ptr,forestSp,hmsgSrc,hpos,htag,hx0,hx1,hx2,nodeLo,nodeMiddle,nodeHigh] <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingRequest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def startWords : List (BitVec 32) := [0xea010113#32, 0x14113c23#32, 0x14813823#32, 0x14913423#32, 0x15213023#32, 0x13313c23#32, 0x13413823#32, 0x13513423#32, 0x13613023#32, 0x11713c23#32, 0x11813823#32, 0x11913423#32, 0x11a13023#32, 0x0fb13c23#32]
theorem startCode : CodeAt signImage 0x3004#64 startWords :=
  Signer.Code.codeAt 2049 startWords (by decide) (by decide +kernel)
shrincs_block startSym := symRun {noAlias:=true} startWords 0x3004#64 15
abbrev startState (s : MachineState) := startSym.res.toState s

def leaveWords : List (BitVec 32) := [0x15813083#32, 0x15013403#32, 0x14813483#32, 0x14013903#32, 0x13813983#32, 0x13013a03#32, 0x12813a83#32, 0x12013b03#32, 0x11813b83#32, 0x11013c03#32, 0x10813c83#32, 0x10013d03#32, 0x0f813d83#32, 0x16010113#32, 0x00008067#32]
theorem leaveCode : CodeAt signImage 0x35f0#64 leaveWords :=
  Signer.Code.codeAt 2428 leaveWords (by decide) (by decide +kernel)
shrincs_block leaveSym := symRun {noAlias:=true} leaveWords 0x35f0#64 16
abbrev leaveState (s : MachineState) := leaveSym.res.toState s

theorem entry (s : MachineState) (pc : s.pc=0x3004#64) (sp : s.getReg .x2=0xe00000#64) :
    let t:=startState s
    Steps signImage s 14 14 t ∧ t.pc=0x303c#64 ∧ t.getReg .x2=0xdffea0#64 ∧
    CallerSaved s t ∧ MemEqOutside [(0xdfff98,0xe00000)] s t := by
  refine ⟨?_,rfl,?_,?_,stack_frame s startSym.res.st _ _ sp _ _ (by decide +kernel)⟩
  · apply symRun_sound startSym startCode s pc
    exact stackValid_sound s _ sp _ (by decide +kernel)
  · simp [startState,Result.toState,SymState.toState_getReg,startSym.res,RegFile.get,E.eval,BinOp.eval,sp]
  · have cert : ∀ i : Fin 13, savedAt 0xe00000#64 (.ofNat 64 (0xe00000-8*(i.val+1)))
          startSym.res.st.mem=some (slotReg i) := by decide +kernel
    intro i
    exact savedAt_sound s _ _ sp _ _ (cert i)

theorem leave (s initial : MachineState) (pc : s.pc=0x35f0#64) (sp : s.getReg .x2=0xdffea0#64)
    (link : initial.getReg .x1=0x100c#64) (saved : CallerSaved initial s) :
    let t:=leaveState s
    Steps signImage s 15 15 t ∧ t.pc=0x100c#64 ∧ t.getReg .x1=0x100c#64 ∧ t.getReg .x2=0xe00000#64 ∧
      t.getReg .x10=s.getReg .x10 ∧ (∀a,t.getMem a=s.getMem a) ∧
      ∀ i : Fin 13,t.getReg (slotReg i)=initial.getReg (slotReg i) := by
  have ra : s.getMem 0xdffff8#64=0x100c#64 := (saved 0).trans link
  refine ⟨?_,?_,?_,?_,rfl,fun _=>rfl,?_⟩
  · apply symRun_sound leaveSym leaveCode s pc
    exact stackValid_sound s _ sp _ (by decide +kernel)
  · simp [leaveState,Result.toState,SymState.toState_pc,leaveSym.res,E.eval,BinOp.eval,sp,ra]
  · simp [leaveState,Result.toState,SymState.toState_getReg,leaveSym.res,RegFile.get,E.eval,BinOp.eval,sp,ra]
  · simp [leaveState,Result.toState,SymState.toState_getReg,leaveSym.res,RegFile.get,E.eval,BinOp.eval,sp]
  · have cert : ∀ i : Fin 13, restoredFrom 0xdffea0#64 (leaveSym.res.st.regs.get (slotReg i))=
        some (.ofNat 64 (0xe00000-8*(i.val+1))) := by decide +kernel
    intro i
    rw [←saved i]
    simp only [leaveState,Result.toState,SymState.toState_getReg]
    exact restoredFrom_sound s _ sp _ _ (cert i)

#print axioms entry
#print axioms leave
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignDecodeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def callWords : List (BitVec 32) := [0x04013583#32, 0x0aa13c23#32, 0x04813503#32, 0x0cb13023#32, 0x05013583#32, 0x001b0637#32, 0x0ca13423#32, 0x0d860a1b#32, 0x0cb13823#32, 0x0b810513#32, 0x00000097#32, 0x32c080e7#32]
theorem callCode : CodeAt signImage 0x32d8#64 callWords :=
  Signer.Code.codeAt 2230 callWords (by decide) (by decide +kernel)
shrincs_block callSym := symRun {noAlias:=true} callWords 0x32d8#64 13
abbrev callState (s : MachineState) := callSym.res.toState s

def headerWords : List (BitVec 32) := [0xf9010113#32, 0x06113423#32, 0x06813023#32, 0x02210413#32, 0x00810593#32, 0x00001097#32, 0xa38080e7#32]
theorem headerCode : CodeAt signImage 0x362c#64 headerWords :=
  Signer.Code.codeAt 2443 headerWords (by decide) (by decide +kernel)
shrincs_block headerSym := symRun {noAlias:=true} headerWords 0x362c#64 8
abbrev headerState (s : MachineState) := headerSym.res.toState s

theorem call (s : MachineState) (pc : s.pc=0x32d8#64) (sp : s.getReg .x2=0xdffea0#64)
    (ans : BitVec 256) (raw : s.getReg .x10=ans.extractLsb' 0 64 ∧ s.getMem 0xdffee0#64=ans.extractLsb' 64 64 ∧ s.getMem 0xdffee8#64=ans.extractLsb' 128 64 ∧ s.getMem 0xdffef0#64=ans.extractLsb' 192 64) :
    let t:=callState s
    Steps signImage s 12 12 t ∧ t.pc=0x362c#64 ∧
    t.getReg .x1=0x3308#64 ∧ t.getReg .x2=0xdffea0#64 ∧ t.getReg .x10=0xdfff58#64 ∧
    t.getMem 0xdfff58#64=ans.extractLsb' 0 64 ∧ t.getMem 0xdfff60#64=ans.extractLsb' 64 64 ∧ t.getMem 0xdfff68#64=ans.extractLsb' 128 64 ∧ t.getMem 0xdfff70#64=ans.extractLsb' 192 64 := by
  obtain ⟨a,b,c,d⟩:=raw
  refine ⟨?_,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · apply symRun_sound callSym callCode s pc
    exact stackValid_sound s _ sp _ (by decide +kernel)
  · exact sp
  · simp [callState,Result.toState,SymState.toState_getReg,callSym.res,RegFile.get,E.eval,BinOp.eval,sp]
  all_goals simp [callState,Result.toState,SymState.toState_getMem,callSym.res,memEval,Addr.eval,E.eval,BinOp.eval,sp,a,b,c,d]

theorem header (s : MachineState) (pc : s.pc=0x362c#64) (sp : s.getReg .x2=0xdffea0#64) :
    let t:=headerState s
    Steps signImage s 7 7 t ∧ t.pc=0x4078#64 ∧ t.getReg .x1=0x3648#64 ∧
    t.getReg .x2=0xdffe30#64 ∧ t.getReg .x11=0xdffe38#64 ∧ t.getReg .x10=s.getReg .x10 ∧
    MemEqOutside [(0xdffe90,0xdffea0)] s t := by
  refine ⟨?_,rfl,rfl,?_,?_,rfl,?_⟩
  · apply symRun_sound headerSym headerCode s pc
    exact stackValid_sound s _ sp _ (by decide +kernel)
  · simp [headerState,Result.toState,SymState.toState_getReg,headerSym.res,RegFile.get,E.eval,BinOp.eval,sp]
  · simp [headerState,Result.toState,SymState.toState_getReg,headerSym.res,RegFile.get,E.eval,BinOp.eval,sp]
  · exact stack_frame s headerSym.res.st _ _ sp _ _ (by decide +kernel)
#print axioms call
#print axioms header
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignDecodeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def seedWords : List (BitVec 32) := [0x00200513#32, 0x06a13c23#32, 0x08013023#32, 0x01003503#32, 0x08a13423#32, 0x01803503#32, 0x08a13823#32, 0x03003503#32, 0x08a13c23#32, 0x03803503#32, 0x0aa13023#32, 0x04003503#32, 0x00000793#32, 0x00000813#32, 0x0aa13423#32, 0x04803503#32, 0xffe00693#32, 0xff311737#32, 0x02571713#32, 0x0aa13823#32, 0x07810513#32, 0x04000593#32, 0x05810613#32, 0x00000293#32]
theorem seedCode : CodeAt signImage 0x303c#64 seedWords :=
  Signer.Code.codeAt 2063 seedWords (by decide) (by decide +kernel)

shrincs_block seedSym := symRun { noAlias := true } seedWords 0x303c#64 25
abbrev seedReady (s : MachineState) := seedSym.res.toState s
abbrev seedSrc : Word := 0xdfff18#64
abbrev seedDst : Word := 0xdffef8#64

theorem seed_steps (s : MachineState) (pc : s.pc=0x303c#64) (sp : s.getReg .x2=0xdffea0#64) :
    Steps signImage s 24 24 (seedReady s) := by
  apply symRun_sound seedSym seedCode s pc
  simp [Result.obligs,seedSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp] <;> decide

theorem seed_regs (s : MachineState) (sp : s.getReg .x2=0xdffea0#64) :
    (seedReady s).pc=0x309c#64 ∧ (seedReady s).getReg .x5=0#64 ∧
    (seedReady s).getReg .x10=seedSrc ∧ (seedReady s).getReg .x11=64#64 ∧ (seedReady s).getReg .x12=seedDst := by
  simp [seedReady,Result.toState,SymState.toState_getReg,SymState.toState_pc,seedSym.res,
    RegFile.get,E.eval,BinOp.eval,sp,seedSrc,seedDst]

theorem seed_words (s : MachineState) (sp : s.getReg .x2=0xdffea0#64) :
    (seedReady s).getMem (seedSrc+0#64)=2#64 ∧
    (seedReady s).getMem (seedSrc+8#64)=0#64 ∧
    (seedReady s).getMem (seedSrc+16#64)=s.getMem 0x10#64 ∧
    (seedReady s).getMem (seedSrc+24#64)=s.getMem 0x18#64 ∧
    (seedReady s).getMem (seedSrc+32#64)=s.getMem 0x30#64 ∧
    (seedReady s).getMem (seedSrc+40#64)=s.getMem 0x38#64 ∧
    (seedReady s).getMem (seedSrc+48#64)=s.getMem 0x40#64 ∧
    (seedReady s).getMem (seedSrc+56#64)=s.getMem 0x48#64 := by
  simp [seedReady,Result.toState,SymState.toState_getMem,seedSym.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,seedSrc]

theorem seed_fetch (s : MachineState) (sp : s.getReg .x2=0xdffea0#64) :
    fetch signImage (seedReady s)=some (.base .ECALL) :=
  (CodeAt.fetch (Signer.Code.codeAt 2087 [0x73#32] (by decide) (by decide +kernel))
    _ (seed_regs s sp).1).trans rfl

#print axioms seed_steps
#print axioms seed_words
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def atPC (phase : Fin 3) (off : Nat) : Word := .ofNat 64 (off+phase.val*0x74)

def shiftWords : List (BitVec 32) := [0x03f7d313#32, 0x00181813#32, 0x00686833#32, 0x00179793#32, 0x00a5d333#32, 0x00137313#32, 0x0067e333#32, 0xfb181ce3#32]
theorem shiftCode0 : CodeAt signImage 0x30ec#64 shiftWords :=
  Signer.Code.codeAt 2107 shiftWords (by decide) (by decide +kernel)
shrincs_block shiftSym0 := symRun {} shiftWords 0x30ec#64 9
theorem shiftCode1 : CodeAt signImage 0x3160#64 shiftWords :=
  Signer.Code.codeAt 2136 shiftWords (by decide) (by decide +kernel)
shrincs_block shiftSym1 := symRun {} shiftWords 0x3160#64 9
theorem shiftCode2 : CodeAt signImage 0x31d4#64 shiftWords :=
  Signer.Code.codeAt 2165 shiftWords (by decide) (by decide +kernel)
shrincs_block shiftSym2 := symRun {} shiftWords 0x31d4#64 9
abbrev shiftResult (p : Fin 3) := if p.val=0 then shiftSym0.res else if p.val=1 then shiftSym1.res else shiftSym2.res
abbrev shiftState (p : Fin 3) (s : MachineState) := (shiftResult p).toState s
theorem shift_run (p : Fin 3) (s : MachineState) (pc : s.pc = atPC p 0x30ec) :
    Steps signImage s 8 8 (shiftState p s) := by
  fin_cases p
  · exact symRun_sound shiftSym0 shiftCode0 s pc (by trivial)
  · exact symRun_sound shiftSym1 shiftCode1 s pc (by trivial)
  · exact symRun_sound shiftSym2 shiftCode2 s pc (by trivial)
def equalWords : List (BitVec 32) := [0x006637b3#32, 0xfb9ff06f#32]
theorem equalCode0 : CodeAt signImage 0x310c#64 equalWords :=
  Signer.Code.codeAt 2115 equalWords (by decide) (by decide +kernel)
shrincs_block equalSym0 := symRun {} equalWords 0x310c#64 3
theorem equalCode1 : CodeAt signImage 0x3180#64 equalWords :=
  Signer.Code.codeAt 2144 equalWords (by decide) (by decide +kernel)
shrincs_block equalSym1 := symRun {} equalWords 0x3180#64 3
theorem equalCode2 : CodeAt signImage 0x31f4#64 equalWords :=
  Signer.Code.codeAt 2173 equalWords (by decide) (by decide +kernel)
shrincs_block equalSym2 := symRun {} equalWords 0x31f4#64 3
abbrev equalResult (p : Fin 3) := if p.val=0 then equalSym0.res else if p.val=1 then equalSym1.res else equalSym2.res
abbrev equalState (p : Fin 3) (s : MachineState) := (equalResult p).toState s
theorem equal_run (p : Fin 3) (s : MachineState) (pc : s.pc = atPC p 0x310c) :
    Steps signImage s 2 2 (equalState p s) := by
  fin_cases p
  · exact symRun_sound equalSym0 equalCode0 s pc (by trivial)
  · exact symRun_sound equalSym1 equalCode1 s pc (by trivial)
  · exact symRun_sound equalSym2 equalCode2 s pc (by trivial)
def otherWords : List (BitVec 32) := [0x00283793#32, 0x0017c793#32]
theorem otherCode0 : CodeAt signImage 0x30c0#64 otherWords :=
  Signer.Code.codeAt 2096 otherWords (by decide) (by decide +kernel)
shrincs_block otherSym0 := symRun {} otherWords 0x30c0#64 3
theorem otherCode1 : CodeAt signImage 0x3134#64 otherWords :=
  Signer.Code.codeAt 2125 otherWords (by decide) (by decide +kernel)
shrincs_block otherSym1 := symRun {} otherWords 0x3134#64 3
theorem otherCode2 : CodeAt signImage 0x31a8#64 otherWords :=
  Signer.Code.codeAt 2154 otherWords (by decide) (by decide +kernel)
shrincs_block otherSym2 := symRun {} otherWords 0x31a8#64 3
abbrev otherResult (p : Fin 3) := if p.val=0 then otherSym0.res else if p.val=1 then otherSym1.res else otherSym2.res
abbrev otherState (p : Fin 3) (s : MachineState) := (otherResult p).toState s
theorem other_run (p : Fin 3) (s : MachineState) (pc : s.pc = atPC p 0x30c0) :
    Steps signImage s 2 2 (otherState p s) := by
  fin_cases p
  · exact symRun_sound otherSym0 otherCode0 s pc (by trivial)
  · exact symRun_sound otherSym1 otherCode1 s pc (by trivial)
  · exact symRun_sound otherSym2 otherCode2 s pc (by trivial)
def subtractWords : List (BitVec 32) := [0x40f007b3#32, 0x00d7f3b3#32, 0x00780833#32, 0x00e7f7b3#32, 0x00f307b3#32, 0x0067b333#32, 0xfff50513#32, 0x00680833#32, 0x02550663#32]
theorem subtractCode0 : CodeAt signImage 0x30c8#64 subtractWords :=
  Signer.Code.codeAt 2098 subtractWords (by decide) (by decide +kernel)
shrincs_block subtractSym0 := symRun {} subtractWords 0x30c8#64 10
theorem subtractCode1 : CodeAt signImage 0x313c#64 subtractWords :=
  Signer.Code.codeAt 2127 subtractWords (by decide) (by decide +kernel)
shrincs_block subtractSym1 := symRun {} subtractWords 0x313c#64 10
theorem subtractCode2 : CodeAt signImage 0x31b0#64 subtractWords :=
  Signer.Code.codeAt 2156 subtractWords (by decide) (by decide +kernel)
shrincs_block subtractSym2 := symRun {} subtractWords 0x31b0#64 10
abbrev subtractResult (p : Fin 3) := if p.val=0 then subtractSym0.res else if p.val=1 then subtractSym1.res else subtractSym2.res
abbrev subtractState (p : Fin 3) (s : MachineState) := (subtractResult p).toState s
theorem subtract_run (p : Fin 3) (s : MachineState) (pc : s.pc = atPC p 0x30c8) :
    Steps signImage s 9 9 (subtractState p s) := by
  fin_cases p
  · exact symRun_sound subtractSym0 subtractCode0 s pc (by trivial)
  · exact symRun_sound subtractSym1 subtractCode1 s pc (by trivial)
  · exact symRun_sound subtractSym2 subtractCode2 s pc (by trivial)
def upper (s : MachineState) := (s.getReg .x16 <<< 1) ||| (s.getReg .x15 >>> 63)
def lower (s : MachineState) := (s.getReg .x15 <<< 1) ||| ((s.getReg .x11 >>> ((s.getReg .x10).toNat%64)) &&& 1#64)

theorem shift_regs (p : Fin 3) (s : MachineState) (one : s.getReg .x17=1#64) :
    let t:=shiftState p s
    t.pc=(if upper s = 1#64 then atPC p 0x310c else atPC p 0x30c0) ∧
    t.getReg .x16=upper s ∧ t.getReg .x6=lower s ∧ RegsPreserved [.x6,.x15,.x16] s t ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · fin_cases p <;> simp [shiftState,shiftResult,Result.toState_pc,shiftSym0.res,shiftSym1.res,shiftSym2.res,
      E.eval,BinOp.eval,CmpOp.eval,upper,atPC,one] <;> (split <;> simp_all)
  · fin_cases p <;>rfl
  · fin_cases p <;>rfl
  · fin_cases p
    · exact SymState.regsPreserved (st:=shiftSym0.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=shiftSym1.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=shiftSym2.res.st) (by decide) s _
  · fin_cases p <;>exact fun _=>rfl

#print axioms shift_regs
#print axioms subtract_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def choose (p : Fin 3) (s : MachineState) := if s.getReg .x16=1#64 then equalState p s else otherState p s

theorem decide_hi (v : Word) : v=1#64 ↔ v.toNat=1 :=
  ⟨fun h=>by rw[h];rfl,fun h=>BitVec.eq_of_toNat_eq h⟩

theorem compare (p : Fin 3) (s : MachineState)
    (pc : s.pc=if s.getReg .x16=1#64 then atPC p 0x310c else atPC p 0x30c0)
    (threshold : s.getReg .x12=.ofNat 64 cutoff) :
    let t:=choose p s
    Steps signImage s 2 2 t ∧ t.pc=atPC p 0x30c8 ∧
    t.getReg .x15=(if want (s.getReg .x16).toNat (s.getReg .x6).toNat then 1#64 else 0#64) ∧
    RegsPreserved [.x15] s t ∧ ∀a,t.getMem a=s.getMem a := by
  by_cases eq:s.getReg .x16=1#64
  · rw [if_pos eq] at pc
    simp only [choose,if_pos eq]
    refine ⟨equal_run p s pc,?_,?_,?_,?_⟩
    · fin_cases p <;>rfl
    · have h : (if BitVec.ult (s.getReg .x12) (s.getReg .x6) then 1#64 else 0#64)=
          (if want (s.getReg .x16).toNat (s.getReg .x6).toNat then 1#64 else 0#64) := by
        rw [threshold,want,if_pos ((decide_hi _).mp eq)]
        rfl
      fin_cases p <;>exact h
    · fin_cases p
      · exact SymState.regsPreserved (st:=equalSym0.res.st) (by decide) s _
      · exact SymState.regsPreserved (st:=equalSym1.res.st) (by decide) s _
      · exact SymState.regsPreserved (st:=equalSym2.res.st) (by decide) s _
    · fin_cases p <;>exact fun _=>rfl
  · rw [if_neg eq] at pc
    simp only [choose,if_neg eq]
    refine ⟨other_run p s pc,?_,?_,?_,?_⟩
    · fin_cases p <;>rfl
    · have h : ((if BitVec.ult (s.getReg .x16) 2#64 then 1#64 else 0#64) ^^^ 1#64)=
          (if want (s.getReg .x16).toNat (s.getReg .x6).toNat then 1#64 else 0#64) := by
        rw [want,if_neg (fun h=>eq ((decide_hi _).mpr h))]
        by_cases small : (s.getReg .x16).toNat<2
        · have u : BitVec.ult (s.getReg .x16) 2#64=true := decide_eq_true small
          simp [u,Nat.not_le.mpr small]
        · have u : BitVec.ult (s.getReg .x16) 2#64=false := decide_eq_false small
          simp [u,Nat.le_of_not_gt small]
      fin_cases p <;>exact h
    · fin_cases p
      · exact SymState.regsPreserved (st:=otherSym0.res.st) (by decide) s _
      · exact SymState.regsPreserved (st:=otherSym1.res.st) (by decide) s _
      · exact SymState.regsPreserved (st:=otherSym2.res.st) (by decide) s _
    · fin_cases p <;>exact fun _=>rfl
#print axioms compare
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def nextLow (s : MachineState) := s.getReg .x6+((0#64-s.getReg .x15) &&& s.getReg .x14)
def nextHigh (s : MachineState) := s.getReg .x16+((0#64-s.getReg .x15) &&& s.getReg .x13)+
  (if BitVec.ult (nextLow s) (s.getReg .x6) then 1#64 else 0#64)

theorem sub_regs (p : Fin 3) (s : MachineState) :
    let t:=subtractState p s
    t.pc=(if s.getReg .x10+0xffffffffffffffff#64=s.getReg .x5 then atPC p 0x3114 else atPC p 0x30ec) ∧
    t.getReg .x15=nextLow s ∧ t.getReg .x16=nextHigh s ∧ t.getReg .x10=s.getReg .x10+0xffffffffffffffff#64 ∧
    RegsPreserved [.x6,.x7,.x10,.x15,.x16] s t ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · fin_cases p <;> simp [subtractState,subtractResult,Result.toState_pc,subtractSym0.res,subtractSym1.res,subtractSym2.res,
      E.eval,BinOp.eval,CmpOp.eval,atPC]
  · fin_cases p <;>rfl
  · fin_cases p <;>rfl
  · fin_cases p <;>rfl
  · fin_cases p
    · exact SymState.regsPreserved (st:=subtractSym0.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=subtractSym1.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=subtractSym2.res.st) (by decide) s _
  · fin_cases p <;>exact fun _=>rfl

theorem mask_add (sel : Bool) (x : Word) :
    (0#64-(if sel then 1#64 else 0#64)) &&& x=(if sel then x else 0#64) := by
  cases sel
  · exact BitVec.zero_and
  · exact BitVec.allOnes_and

theorem sub_value (s : MachineState)
    (bound : (s.getReg .x16).toNat*width+(s.getReg .x6).toNat<2*modulus)
    (flag : s.getReg .x15=(if want (s.getReg .x16).toNat (s.getReg .x6).toNat then 1#64 else 0#64))
    (top : s.getReg .x13=0xfffffffffffffffe#64) (bot : s.getReg .x14=.ofNat 64 negLow) :
    (nextHigh s).toNat*width+(nextLow s).toNat=((s.getReg .x16).toNat*width+(s.getReg .x6).toNat)%modulus := by
  let hi:=(s.getReg .x16).toNat
  let lo:=(s.getReg .x6).toNat
  let sel:=want hi lo
  have hh:=subtract_halves hi lo (s.getReg .x6).isLt bound
  let low:=(lo+(if sel then negLow else 0))%width
  have lowEq : (nextLow s).toNat=low := by
    unfold nextLow
    rw [flag,bot,mask_add,BitVec.toNat_add]
    change (lo+(if sel then BitVec.ofNat 64 negLow else 0#64).toNat)%width=low
    cases hs:sel <;>simp [low,hs,negLow,width]
  have carry : BitVec.ult (nextLow s) (s.getReg .x6)=decide (low<lo) := by
    change decide ((nextLow s).toNat<lo)=_
    rw [lowEq]
  rw [lowEq,nextHigh,carry,flag,top,mask_add,BitVec.toNat_add,BitVec.toNat_add]
  change ((hi+(if sel then 0xfffffffffffffffe#64 else 0#64).toNat)%width+
    (if decide (low<lo) then 1#64 else 0#64).toNat)%width*width+low=_
  rw [Nat.mod_add_mod]
  change ((hi+(if sel then 0xfffffffffffffffe#64 else 0#64).toNat)+
    (if decide (low<lo) then 1#64 else 0#64).toNat)%width*width+low=_
  dsimp only at hh
  change ((hi+(if sel then width-2 else 0)+(if low<lo then 1 else 0))%width)*width+low=(hi*width+lo)%modulus at hh
  cases hs:sel <;> by_cases lt:low<lo <;> simpa only [hs,lt,if_true,if_false,Bool.false_eq_true,
    decide_true,decide_false,hi,lo,show (1#64).toNat=1 from rfl,show (0#64).toNat=0 from rfl,
    show (0xfffffffffffffffe#64).toNat=width-2 from rfl] using hh

#print axioms sub_regs
#print axioms sub_value
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def trialWords : List (BitVec 32) := [0x0109b503#32, 0x00e6c5b3#32, 0x00b9b023#32, 0x00851513#32, 0x00350513#32, 0x0aa13c23#32, 0x0c013023#32, 0x0009b503#32, 0x0ca13423#32, 0x0089b503#32, 0x0ca13823#32, 0x03003503#32, 0x0ca13c23#32, 0x03803503#32, 0x0ea13023#32, 0x04003503#32, 0x0ea13423#32, 0x04803503#32, 0x0ea13823#32, 0x0b810513#32, 0x04000593#32, 0x02010613#32, 0x00000293#32]
theorem trialCode : CodeAt signImage 0x3228#64 trialWords :=
  Signer.Code.codeAt 2186 trialWords (by decide) (by decide +kernel)

shrincs_block trialSym := symRun { noAlias := true } trialWords 0x3228#64 24
abbrev trialReady (s : MachineState) := trialSym.res.toState s
abbrev trialSrc : Word := 0xdfff58#64
abbrev trialDst : Word := 0xdffec0#64

theorem trial_steps (s : MachineState) (pc : s.pc=0x3228#64) (sp : s.getReg .x2=0xdffea0#64) (ptr : s.getReg .x19=0x10a0#64) :
    Steps signImage s 23 23 (trialReady s) := by
  apply symRun_sound trialSym trialCode s pc
  simp [Result.obligs,trialSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,ptr] <;> decide

theorem trial_regs (s : MachineState) (sp : s.getReg .x2=0xdffea0#64) :
    (trialReady s).pc=0x3284#64 ∧ (trialReady s).getReg .x5=0#64 ∧
    (trialReady s).getReg .x10=trialSrc ∧ (trialReady s).getReg .x11=64#64 ∧ (trialReady s).getReg .x12=trialDst := by
  simp [trialReady,Result.toState,SymState.toState_getReg,SymState.toState_pc,trialSym.res,
    RegFile.get,E.eval,BinOp.eval,sp,trialSrc,trialDst]

theorem trial_words (s : MachineState) (sp : s.getReg .x2=0xdffea0#64) (ptr : s.getReg .x19=0x10a0#64) :
    (trialReady s).getMem (trialSrc+0#64)=((s.getMem 0x10b0#64 <<< 8)+3#64) ∧
    (trialReady s).getMem (trialSrc+8#64)=0#64 ∧
    (trialReady s).getMem (trialSrc+16#64)=(s.getReg .x13 ^^^ s.getReg .x14) ∧
    (trialReady s).getMem (trialSrc+24#64)=s.getMem 0x10a8#64 ∧
    (trialReady s).getMem (trialSrc+32#64)=s.getMem 0x30#64 ∧
    (trialReady s).getMem (trialSrc+40#64)=s.getMem 0x38#64 ∧
    (trialReady s).getMem (trialSrc+48#64)=s.getMem 0x40#64 ∧
    (trialReady s).getMem (trialSrc+56#64)=s.getMem 0x48#64 := by
  simp [trialReady,Result.toState,SymState.toState_getMem,trialSym.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,trialSrc,ptr]

theorem trial_fetch (s : MachineState) (sp : s.getReg .x2=0xdffea0#64) :
    fetch signImage (trialReady s)=some (.base .ECALL) :=
  (CodeAt.fetch (Signer.Code.codeAt 2209 [0x73#32] (by decide) (by decide +kernel))
    _ (trial_regs s sp).1).trans rfl

#print axioms trial_steps
#print axioms trial_words
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

theorem seed_input (s : MachineState) (sp : s.getReg .x2=0xdffea0#64) (sk : SecretKey) (msg : Message)
    (key2 : s.getMem 0x10#64=BitVec.ofNat 64 (word64 sk 2))
    (key3 : s.getMem 0x18#64=BitVec.ofNat 64 (word64 sk 3)) (hm : MsgAt s msg) :
    hashInput (seedReady s)=seedQuery sk msg := by
  obtain ⟨_,_,src,len,_⟩:=seed_regs s sp
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩:=seed_words s sp
  change (seedReady s).getMem seedSrc=_ at w0
  unfold seedQuery
  rw [frame_pack]
  apply hashInput_eq_qBlock1 _ _ src len (by decide) (by decide)
  · exact w0
  · exact w1
  · exact w2.trans key2
  · exact w3.trans key3
  · exact w4.trans (hm 0)
  · exact w5.trans (hm 1)
  · exact w6.trans (hm 2)
  · exact w7.trans (hm 3)

theorem seed_query (s : MachineState) (pc : s.pc=0x303c#64) (sp : s.getReg .x2=0xdffea0#64)
    (sk : SecretKey) (msg : Message) (key2 : s.getMem 0x10#64=BitVec.ofNat 64 (word64 sk 2))
    (key3 : s.getMem 0x18#64=BitVec.ofNat 64 (word64 sk 3)) (hm : MsgAt s msg) :
    SimRun signImage s (qQuery (seedQuery sk msg)) 25
      (fun t ans c=>t=writeHash (seedReady s) ans ∧ c=⟨25,24+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨_,reg,src,len,dst⟩:=seed_regs s sp
  have valid:=hashArgumentsValid_of (seedReady s) seedSrc seedDst 1 src len dst (by decide) (by decide)
    (by decide) (by decide) (by decide)
  apply (SimRun.steps_then (seed_steps s pc sp) (SimRun.of_hash (seed_fetch s sp) reg valid
    (seed_input s sp sk msg key2 key3 hm))).conseq (by decide)
  rintro t ans c ⟨c',⟨ht,rfl⟩,_,rfl⟩ _
  exact ⟨ht,rfl⟩
#print axioms seed_query

theorem trial_input (s : MachineState) (sp : s.getReg .x2=0xdffea0#64) (salt : Nat) (msg : Message)
    (ptr : s.getReg .x19=0x10a0#64)
    (low : s.getReg .x13 ^^^ s.getReg .x14=BitVec.ofNat 64 salt)
    (mid : s.getMem 0x10a8#64=BitVec.ofNat 64 (salt/2^64))
    (top : s.getMem 0x10b0#64=BitVec.ofNat 64 (salt/2^128)) (hm : MsgAt s msg) :
    hashInput (trialReady s)=hmsgQuery salt msg := by
  obtain ⟨_,_,src,len,_⟩:=trial_regs s sp
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩:=trial_words s sp ptr
  change (trialReady s).getMem trialSrc=_ at w0
  unfold hmsgQuery
  rw [frame_pack]
  apply hashInput_eq_qBlock1 _ _ src len (by decide) (by decide)
  · rw [w0,top,tagWord]
  · exact w1
  · exact w2.trans low
  · exact w3.trans mid
  · exact w4.trans (hm 0)
  · exact w5.trans (hm 1)
  · exact w6.trans (hm 2)
  · exact w7.trans (hm 3)

theorem trial_query (s : MachineState) (pc : s.pc=0x3228#64) (sp : s.getReg .x2=0xdffea0#64)
    (salt : Nat) (msg : Message) (ptr : s.getReg .x19=0x10a0#64)
    (low : s.getReg .x13 ^^^ s.getReg .x14=BitVec.ofNat 64 salt)
    (mid : s.getMem 0x10a8#64=BitVec.ofNat 64 (salt/2^64))
    (top : s.getMem 0x10b0#64=BitVec.ofNat 64 (salt/2^128)) (hm : MsgAt s msg) :
    SimRun signImage s (qQuery (hmsgQuery salt msg)) 24
      (fun t ans c=>t=writeHash (trialReady s) ans ∧ c=⟨24,23+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨_,reg,src,len,dst⟩:=trial_regs s sp
  have valid:=hashArgumentsValid_of (trialReady s) trialSrc trialDst 1 src len dst (by decide) (by decide)
    (by decide) (by decide) (by decide)
  apply (SimRun.steps_then (trial_steps s pc sp ptr) (SimRun.of_hash (trial_fetch s sp) reg valid
    (trial_input s sp salt msg ptr low mid top hm))).conseq (by decide)
  rintro t ans c ⟨c',⟨ht,rfl⟩,_,rfl⟩ _
  exact ⟨ht,rfl⟩
#print axioms trial_query
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192

def addressWords : List (BitVec 32) := [0x02013503#32, 0x0007b583#32, 0x0087b603#32, 0x0107b283#32, 0x01b51313#32, 0x03935313#32, 0x01f33313#32, 0x00134313#32, 0x00131313#32, 0x00680333#32]
theorem addressCode : CodeAt signImage 0x3288#64 addressWords :=
  Signer.Code.codeAt 2210 addressWords (by decide) (by decide +kernel)
shrincs_block addressSym := symRun {} addressWords 0x3288#64 11
abbrev addressState (s : MachineState) := addressSym.res.toState s

def readWords : List (BitVec 32) := [0x00035303#32]
theorem readCode : CodeAt signImage 0x32b0#64 readWords :=
  Signer.Code.codeAt 2220 readWords (by decide) (by decide +kernel)

def branchWords : List (BitVec 32) := [0x04b13023#32, 0x04c13423#32, 0x02555593#32, 0x04513823#32, 0x0065ea63#32]
theorem branchCode : CodeAt signImage 0x32b4#64 branchWords :=
  Signer.Code.codeAt 2221 branchWords (by decide) (by decide +kernel)
shrincs_block branchSym := symRun {} branchWords 0x32b4#64 6
abbrev branchState (s : MachineState) := branchSym.res.toState s

def retryWords : List (BitVec 32) := [0x00170713#32, 0xf5171ee3#32]
theorem retryCode : CodeAt signImage 0x32c8#64 retryWords :=
  Signer.Code.codeAt 2226 retryWords (by decide) (by decide +kernel)
shrincs_block retrySym := symRun {} retryWords 0x32c8#64 3
abbrev retryState (s : MachineState) := retrySym.res.toState s

def exhaustWords : List (BitVec 32) := [0x00100513#32, 0x31c0006f#32]
theorem exhaustCode : CodeAt signImage 0x32d0#64 exhaustWords :=
  Signer.Code.codeAt 2228 exhaustWords (by decide) (by decide +kernel)
shrincs_block exhaustSym := symRun {} exhaustWords 0x32d0#64 3
abbrev exhaustState (s : MachineState) := exhaustSym.res.toState s
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem retry (s : MachineState) (pc : s.pc=0x32c8#64) (n : Nat) (small : n<2^25)
    (counter : s.getReg .x14=BitVec.ofNat 64 n) (limit : s.getReg .x17=0x2000000#64) :
    let t:=retryState s
    Steps signImage s 2 2 t ∧ t.pc=(if n+1=2^25 then 0x32d0#64 else 0x3228#64) ∧
    t.getReg .x14=BitVec.ofNat 64 (n+1) ∧ RegsPreserved [.x14] s t ∧ ∀a,t.getMem a=s.getMem a := by
  have add : s.getReg .x14+1#64=BitVec.ofNat 64 (n+1) := by rw [counter,BitVec.ofNat_add]
  have same : BitVec.ofNat 64 (n+1)=0x2000000#64 ↔ n+1=2^25 := by
    constructor
    · intro h
      have v:=congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n+1<2^64)] at v
      exact v
    · intro h;rw [h];rfl
  refine ⟨symRun_sound retrySym retryCode s pc (by trivial),?_,add,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  simp only [retryState,Result.toState_pc,retrySym.res,E.eval,BinOp.eval,CmpOp.eval,add,limit]
  by_cases hit : n+1=2^25
  · simp [hit,same.mpr hit]
  · simp [hit,mt same.mp hit] <;> omega

theorem exhaust (s : MachineState) (pc : s.pc=0x32d0#64) :
    let t:=exhaustState s
    Steps signImage s 2 2 t ∧ t.pc=0x35f0#64 ∧ t.getReg .x10=1#64 ∧
    RegsPreserved [.x10] s t ∧ ∀a,t.getMem a=s.getMem a :=
  ⟨symRun_sound exhaustSym exhaustCode s pc (by trivial),rfl,rfl,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩

#print axioms retry
#print axioms exhaust
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.TreeBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
theorem keep3740 (s:MachineState) : RegsPreserved [.x31,.x19,.x29,.x22,.x7] s (b3740 s) :=by
  exact SymState.regsPreserved (st:=b3740Sym.res.st) (by decide +kernel) s _
theorem keep3754 (s:MachineState) : RegsPreserved [.x10] s (b3754 s) :=by
  intro q h;cases q <;>first | (exfalso;apply h;decide) | rfl
theorem keep3758 (s:MachineState) : RegsPreserved [.x28,.x15,.x11,.x10] s (b3758 s) :=by
  exact SymState.regsPreserved (st:=b3758Sym.res.st) (by decide +kernel) s _
theorem keep3778 (s:MachineState) : RegsPreserved [.x6] s (b3778 s) :=by
  intro q h;cases q <;>first | (exfalso;apply h;decide) | rfl
theorem keep377c (s:MachineState) : RegsPreserved [.x10,.x11,.x16,.x6] s (b377c s) :=by
  exact SymState.regsPreserved (st:=b377cSym.res.st) (by decide +kernel) s _
theorem keep3790 (s:MachineState) : RegsPreserved [.x16] s (b3790 s) :=by
  intro q h;cases q <;>first | (exfalso;apply h;decide) | rfl
theorem keep3794 (s:MachineState) : RegsPreserved [.x17,.x5,.x28,.x29] s (b3794 s) :=by
  exact SymState.regsPreserved (st:=b3794Sym.res.st) (by decide +kernel) s _
theorem keep37ac (s:MachineState) : RegsPreserved [.x12] s (b37ac s) :=by
  intro q h;cases q <;>first | (exfalso;apply h;decide) | rfl
theorem keep37b0 (s:MachineState) : RegsPreserved [.x12,.x16] s (b37b0 s) :=by
  exact SymState.regsPreserved (st:=b37b0Sym.res.st) (by decide +kernel) s _
theorem keep37c4 (s:MachineState) : RegsPreserved [.x12] s (b37c4 s) :=by
  exact SymState.regsPreserved (st:=b37c4Sym.res.st) (by decide +kernel) s _
theorem keep37c8 (s:MachineState) : RegsPreserved [.x16,.x7] s (b37c8 s) :=by
  exact SymState.regsPreserved (st:=b37c8Sym.res.st) (by decide +kernel) s _
theorem keep37d0 (s:MachineState) : RegsPreserved [.x17] s (b37d0 s) :=by
  intro q h;cases q <;>first | (exfalso;apply h;decide) | rfl
theorem keep37d4 (s:MachineState) : RegsPreserved [.x20,.x6,.x5,.x30,.x21,.x15,.x23] s (b37d4 s) :=by
  exact SymState.regsPreserved (st:=b37d4Sym.res.st) (by decide +kernel) s _
theorem keep37f4 (s:MachineState) : RegsPreserved [.x15,.x28,.x29,.x16,.x7] s (b37f4 s) :=by
  exact SymState.regsPreserved (st:=b37f4Sym.res.st) (by decide +kernel) s _
theorem keep381c (s:MachineState) : RegsPreserved [.x28,.x7,.x13,.x6,.x5] s (b381c s) :=by
  exact SymState.regsPreserved (st:=b381cSym.res.st) (by decide +kernel) s _
theorem keep383c (s:MachineState) : RegsPreserved [.x17,.x16,.x13,.x27] s (b383c s) :=by
  exact SymState.regsPreserved (st:=b383cSym.res.st) (by decide +kernel) s _
theorem keep385c (s:MachineState) : RegsPreserved [.x13,.x25,.x10] s (b385c s) :=by
  exact SymState.regsPreserved (st:=b385cSym.res.st) (by decide +kernel) s _
theorem keep387c (s:MachineState) : RegsPreserved [.x8,.x24,.x18,.x10,.x26,.x19] s (b387c s) :=by
  exact SymState.regsPreserved (st:=b387cSym.res.st) (by decide +kernel) s _
theorem mem3740 (s:MachineState) (x:Word) : (b3740 s).getMem x=s.getMem x:=rfl
theorem mem3754 (s:MachineState) (x:Word) : (b3754 s).getMem x=s.getMem x:=rfl
theorem mem3758 (s:MachineState) (x:Word) : (b3758 s).getMem x=s.getMem x:=rfl
theorem mem3778 (s:MachineState) (x:Word) : (b3778 s).getMem x=s.getMem x:=rfl
theorem mem377c (s:MachineState) (x:Word) : (b377c s).getMem x=s.getMem x:=rfl
theorem mem3790 (s:MachineState) (x:Word) : (b3790 s).getMem x=s.getMem x:=rfl
theorem mem37ac (s:MachineState) (x:Word) : (b37ac s).getMem x=s.getMem x:=rfl
theorem mem37b0 (s:MachineState) (x:Word) : (b37b0 s).getMem x=s.getMem x:=rfl
theorem mem37c4 (s:MachineState) (x:Word) : (b37c4 s).getMem x=s.getMem x:=rfl
theorem mem37c8 (s:MachineState) (x:Word) : (b37c8 s).getMem x=s.getMem x:=rfl
theorem mem37d0 (s:MachineState) (x:Word) : (b37d0 s).getMem x=s.getMem x:=rfl
theorem mem37d4 (s:MachineState) (x:Word) : (b37d4 s).getMem x=s.getMem x:=rfl
theorem mem387c (s:MachineState) (x:Word) : (b387c s).getMem x=s.getMem x:=rfl
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeTable
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem xor_low (x count : Nat) :
    BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 count=BitVec.ofNat 64 (x ^^^ count) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor,BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_xor]
  by_cases h : i<64 <;> simp [h]

theorem xor_high (x count bits : Nat) (small : count<2^bits) : (x^^^count)/2^bits=x/2^bits := by
  have zero : count >>> bits=0 := by rw [Nat.shiftRight_eq_div_pow];exact Nat.div_eq_of_lt small
  rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,zero,Nat.xor_zero,Nat.shiftRight_eq_div_pow]

end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end
