import ShrincsGolfCandidate.Caps2833.Forest.Packing

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardRequest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def words : List (BitVec 32) := [0x0d413423#32, 0x0004b283#32, 0x0c513823#32, 0x0cb13c23#32, 0x0ec13023#32, 0x0e013423#32, 0x0e013823#32, 0x0ea13c23#32, 0x10013023#32, 0x0c810513#32, 0x04000593#32, 0x0a810613#32, 0x00000293#32]
theorem code : CodeAt verifyImage 0x2c64#64 words :=
  Verify.Code.codeAt 1817 words (by decide) (by decide +kernel)
shrincs_block machine := symRun {noAlias:=true} words 0x2c64#64 14
abbrev ready (s : MachineState) := machine.res.toState s

theorem steps (s : MachineState) (pc : s.pc=0x2c64#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) : Steps verifyImage s 13 13 (ready s) := by
  apply symRun_sound machine code s pc
  simp [Result.obligs,machine.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,ptr,forestSp] <;> decide

theorem regs (s : MachineState) (sp : s.getReg .x2=forestSp) :
    (ready s).pc=0x2c98#64 ∧ (ready s).getReg .x5=0#64 ∧ (ready s).getReg .x10=hmsgSrc ∧
    (ready s).getReg .x11=64#64 ∧ (ready s).getReg .x12=0xdfff38#64 := by
  simp [ready,Result.toState,SymState.toState_getReg,SymState.toState_pc,machine.res,RegFile.get,E.eval,BinOp.eval,sp,forestSp,hmsgSrc]

theorem run (s : MachineState) (pc : s.pc=0x2c64#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) (pos tag x : Nat)
    (hpos : s.getMem 0x1b00d8#64=BitVec.ofNat 64 pos)
    (htag : s.getReg .x20=BitVec.ofNat 64 tag)
    (hx0 : s.getReg .x11=nodeLo x)
    (hx1 : s.getReg .x12=nodeMiddle x false)
    (hx2 : s.getReg .x10=nodeHigh x false) :
    SimRun verifyImage s (qQuery (nodeQuery pos tag x 0 false)) 14
      (fun t ans c=>t=writeHash (ready s) ans ∧ c=⟨14,13+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨rpc,zero,source,len,target⟩:=regs s sp
  have fetching : fetch verifyImage (ready s)=some (.base .ECALL) :=
    (CodeAt.fetch (Verify.Code.codeAt 1830 [0x73#32] (by decide) (by decide +kernel)) _ rpc).trans rfl
  have valid:=hashArgumentsValid_of (ready s) hmsgSrc 0xdfff38#64 1 source len target
    (by decide) (by decide) (by decide) (by decide) (by decide)
  apply node_query_run (steps s pc sp ptr) fetching zero valid pos tag x 0 false source len (by decide) (by decide)
  constructor <;> simp [ready,Result.toState,SymState.toState_getMem,machine.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,ptr,forestSp,hmsgSrc,hpos,htag,hx0,hx1,hx2,nodeLo,nodeMiddle,nodeHigh] <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardRequest
