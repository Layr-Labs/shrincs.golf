import ShrincsGolfCandidate.Sparse2928.Proof.SparseWireOffsets
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWirePayload
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireLane
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def flags (i : Fin 180) : SymState :=
  (pin (pin (pin (pin (pin (pin (pin (pin SymState.init .x12 (BitVec.ofNat 64 i.val)) .x13 (BitVec.ofNat 64 i.val)) .x16 ((BitVec.ofNat 32 (i.val+2^32-90)).signExtend 64)) .x17 59) .x5 54) .x7 90) .x28 120) .x29 152)

def next (i : Fin 180) : Word := if (Wire.lane i).isSome then 0x2414 else 0x2430

def classify (i : Fin 180) : Option Result := pathRun {} Images.verifyImage (next i) 17 0x2504 (flags i)

def preserved : List Reg := [.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29]

def inspected (i : Fin 180) (r : Result) : Bool :=
  E.beq r.pc (.c (next i)) && r.st.mem.isEmpty && r.st.obl.isEmpty && decide (r.steps≤15 ∧ r.cycles≤15) &&
    ((Wire.lane i).isSome || E.beq (r.st.regs.get .x30) (.c 0)) &&
    preserved.all (fun q=> E.beq (r.st.regs.get q) ((flags i).regs.get q))

theorem checked : ∀ i : Fin 180, (classify i).any (inspected i)=true := by decide +kernel

end ShrincsGolfCandidate.Sparse2928.VerifyWireLane
