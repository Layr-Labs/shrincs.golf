import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestWalk

namespace ShrincsGolfCandidate.Sparse2928.VerifyForestPairs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
abbrev reader : Word := 0xffeb08
abbrev result : Word := 0xffeae8

shrincs_block row := pathRun {} Images.verifyImage 0 23 0x19a8 pinned
def outerPins:=pin pinned .x18 reader
shrincs_block outer := pathRun {} Images.verifyImage 0 23 0x1bb8 outerPins

inductive Site | row | outer deriving DecidableEq
def before : Site→Word | .row=>0x19a8 | .outer=>0x1bb8
def post : Site→Word | .row=>0x1a04 | .outer=>0x1c14
def output : Site→Nat | .row=>dst | .outer=>0xffe7e0
def code : Site→Result | .row=>row.res | .outer=>outer.res
def leftLo : Site→Reg | .row=>.x15 | .outer=>.x28
def leftHi : Site→Reg | .row=>.x5 | .outer=>.x29
def leftBit : Site→Reg | .row=>.x14 | .outer=>.x7
def rightLo : Site→Reg | .row=>.x30 | .outer=>.x11
def rightHi : Site→Reg | .row=>.x29 | .outer=>.x10
def rightBit : Site→Reg | .row=>.x31 | .outer=>.x12

theorem actual (w : Site) (s : MachineState) (pc:s.pc=before w) (stack : s.getReg .x2=sp)
    (read : w=.outer → s.getReg .x18=reader) :
    let t:=(code w).toState s
    Steps Images.verifyImage s 22 22 t ∧ fetch Images.verifyImage t=some (.base .ECALL) ∧
      t.getReg .x5=0 ∧ t.getReg .x10=BitVec.ofNat 64 src ∧ t.getReg .x11=64 ∧
      t.getReg .x12=BitVec.ofNat 64 (output w) := by
  cases w with
  | row => exact ⟨path_steps row trivial (pin_entry (init_entry s pc) stack),path_ecall row trivial rfl,rfl,rfl,rfl,rfl⟩
  | outer => exact ⟨path_steps outer trivial (pin_entry (pin_entry (init_entry s pc) stack) (read rfl)),
    path_ecall outer trivial rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestPairs
