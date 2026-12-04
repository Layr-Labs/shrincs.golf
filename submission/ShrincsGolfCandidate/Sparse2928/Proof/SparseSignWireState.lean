import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireCounters
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireAdvance
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireBit
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWireOffsets
namespace ShrincsGolfCandidate.Sparse2928.SignWireState
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open SignWireBit (W origin)
set_option maxRecDepth 20000
set_option maxHeartbeats 800000
abbrev input : Nat := 0xffe168
abbrev stack : Word := 0xffe140
def outWord (i : Nat) : Word := W (origin+8*i)
def outside (a : Word) := a.toNat<origin ∨ origin+2928≤a.toNat
instance (a : Word) : Decidable (outside a) := by unfold outside;infer_instance

def counter (w : Wire.Signature) (j : Fin 5) : BitVec 32 := VerifyWireCounters.counter (Wire.rawView w) j

structure Raw (s : MachineState) (w : Wire.Signature) : Prop where
  nonce (i : Fin 2) : s.getMem (W (input+8*i.val))=w.extractLsb' (64*i.val) 64
  lows (i : Fin 180) : s.getMem (SignWirePayload.src i)=((Wire.rawView w).nodes i).1
  highs (i : Fin 180) : s.getMem (SignWirePayload.src i+8)=((Wire.rawView w).nodes i).2.1
  tops (i : Fin 180) : (s.getMem (SignWirePayload.src i+16)).getLsbD 0=((Wire.rawView w).nodes i).2.2.getLsbD 0
  ctrs (j : Fin 5) : s.getWord32 (W (0xfff258+4*j.val))=counter w j

theorem Raw.frame {s t : MachineState} {w : Wire.Signature} (raw : Raw s w)
    (f : ∀ a,outside a → t.getMem a=s.getMem a) : Raw t w := by
  constructor
  · intro i;exact (f _ (by revert i;decide +kernel)).trans (raw.nonce i)
  · intro i;exact (f _ (by revert i;decide +kernel)).trans (raw.lows i)
  · intro i;exact (f _ (by revert i;decide +kernel)).trans (raw.highs i)
  · intro i;exact (congrArg (fun x : Word=>x.getLsbD 0) (f _ (by revert i;decide +kernel))).trans (raw.tops i)
  · intro j;exact (congrArg (fun v=>extractWord32 v (byteOffset (W (0xfff258+4*j.val))/4))
      (f _ (show outside (alignToDword (W (0xfff258+4*j.val))) by revert j;decide +kernel))).trans (raw.ctrs j)

structure Stored (m : Word→Word) (w : Wire.Signature) (low cursor : Nat) : Prop where
  lows (n : Nat) (h:n<low) : m (outWord n)=w.extractLsb' (64*n) 64
  bits (q : Nat) (lo:23168≤q) (hi:q<23424) :
    (m (SignWireBit.addr q)).getLsbD (q%64)=(decide (q<cursor) && w.getLsbD q)

abbrev Stream (s : MachineState) := Stored s.mem

structure Loop (s : MachineState) (n : Nat) : Prop where
  pc : s.pc=SignWireAdvance.pcAt n
  row : SignWireAdvance.Row s n
  out : s.getReg .x8= W origin
  bitpos : s.getReg .x10=W (23168+VerifyWireHigh.count n)
  k59 : s.getReg .x16=59
  k54 : s.getReg .x17=54
  k90 : s.getReg .x6=90
  k120 : s.getReg .x7=120
  k152 : s.getReg .x28=152
  sp : s.getReg .x2=stack
  ctr : s.getReg .x18=0xfff258
end ShrincsGolfCandidate.Sparse2928.SignWireState
