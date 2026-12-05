import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeBlocks
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUnrank
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeChoose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option maxRecDepth 32000
set_option maxHeartbeats 2500000
def start (j k n : Nat) := pin (pin (pin (pin SymState.init .x8 (BitVec.ofNat 64 k)) .x10 (BitVec.ofNat 64 j)) .x28 3) .x30 (BitVec.ofNat 64 n)
def stop (n : Nat) : Word := if n=0 then 0x1388 else 0x13d8
def run (j k n : Nat) := pathRun {} Images.verifyImage (stop n) 30 0x13a8 (start j k n)
def high (j k n : Nat) := min (RankedWords.slotCap (j=10) k) n

def expectedReg (j k n : Nat) (reg : Reg) : E :=
  if reg = .x21 then .c 0 else if n>0 ∧ reg=.x22 then .c (BitVec.ofNat 64 (high j k n)) else
    if n>0 ∧ reg=.x23 then .bin .add (.reg .x20) (.c (BitVec.ofNat 64 (2*n))) else (start j k n).regs.get reg

def regs : List Reg := [.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,
  .x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]

def valid (j k n : Nat) (r : Result) : Bool :=
  r.pc.beq (.c (stop n)) && r.st.mem.isEmpty && r.st.obl.isEmpty && decide (r.steps≤20 ∧ r.cycles = r.steps) &&
    regs.all (fun g => (r.st.regs.get g).beq (expectedReg j k n g))

def checked (j k n : Nat) := (run j k n).any (valid j k n)
theorem test : checked 0 0 12 = true := by decide +kernel
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeChoose
