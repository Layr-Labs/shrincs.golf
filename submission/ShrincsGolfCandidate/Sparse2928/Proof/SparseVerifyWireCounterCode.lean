import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireFields
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireCounterCode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

def bitE (k : Nat) : E :=
  let addr:=BitVec.ofNat 64 (80+(k/64)*8)
  .bin .and (.bin (.w .srl) (.un (.ld .bu ((k/8)%8)) (.ld (.c addr))) (.c (BitVec.ofNat 64 (k%8)))) (.c 1)

def accum (atBit : Nat) : Nat→E
  | 0 => .c 0
  | n+1 => .bin .or (.bin (.w .sll) (bitE (atBit+n)) (.c (BitVec.ofNat 64 n))) (accum atBit n)

def entry := pin (pin (pin SymState.init .x9 80) .x10 23306) .x18 0xfffda8

shrincs_block f := pathRun {} Images.verifyImage 0x2594 285 0x2558 entry
theorem f_field (s : MachineState) : (f.res.toState s).getReg .x13=(accum 23306 25).eval s :=
  congrArg (E.eval s) (E.beq_eq (show E.beq (f.res.st.regs.get .x13) (accum 23306 25)=true by decide +kernel))

shrincs_block h0 := pathRun {} Images.verifyImage 0x25d4 285 0x2594 entry
theorem h0_field (s : MachineState) : (h0.res.toState s).getReg .x12=(accum 23331 23).eval s :=
  congrArg (E.eval s) (E.beq_eq (show E.beq (h0.res.st.regs.get .x12) (accum 23331 23)=true by decide +kernel))

shrincs_block h1 := pathRun {} Images.verifyImage 0x2614 285 0x25d4 entry
theorem h1_field (s : MachineState) : (h1.res.toState s).getReg .x13=(accum 23354 23).eval s :=
  congrArg (E.eval s) (E.beq_eq (show E.beq (h1.res.st.regs.get .x13) (accum 23354 23)=true by decide +kernel))

shrincs_block h2 := pathRun {} Images.verifyImage 0x2654 285 0x2614 entry
theorem h2_field (s : MachineState) : (h2.res.toState s).getReg .x12=(accum 23377 23).eval s :=
  congrArg (E.eval s) (E.beq_eq (show E.beq (h2.res.st.regs.get .x12) (accum 23377 23)=true by decide +kernel))

shrincs_block h3 := pathRun {} Images.verifyImage 0x2694 285 0x2654 entry
theorem h3_field (s : MachineState) : (h3.res.toState s).getReg .x13=(accum 23400 22).eval s :=
  congrArg (E.eval s) (E.beq_eq (show E.beq (h3.res.st.regs.get .x13) (accum 23400 22)=true by decide +kernel))

end ShrincsGolfCandidate.Sparse2928.VerifyWireCounterCode
