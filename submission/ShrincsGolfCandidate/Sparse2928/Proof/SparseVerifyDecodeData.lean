import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeGate
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUnrank
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option maxRecDepth 32000
set_option maxHeartbeats 800000

/-- The linked 512-byte immutable verification data segment. -/
def embedded : MachineState := initialMachine.writeBytesAsWords 0xfffe00 Images.verifyData

def Present (s : MachineState) : Prop := ∀ a : Word, 0xfffe00≤a.toNat → s.getMem a=embedded.getMem a

def row (last : Bool) (k : Nat) := 0xfffe68+(if last then 204 else 0)+34*(k+1)
def cell (last : Bool) (k n : Nat) : Word := BitVec.ofNat 64 (row last k+2*n)

theorem bounds : ∀ (last : Bool) (k : Fin 5) (n : Fin 17),
    accessValid (cell last k.val n.val) 2 = true ∧ 0xfffe00≤(alignToDword (cell last k.val n.val)).toNat ∧
      RankedWords.suffixWays last (k.val+1) n.val<2^31 := by decide +kernel

private theorem middle : ∀ (k : Fin 5) (n : Fin 17), (embedded.getHalfword (cell false k.val n.val)).setWidth 64 =
    BitVec.ofNat 64 (RankedWords.suffixWays false (k.val+1) n.val) := by decide +kernel
private theorem terminal : ∀ (k : Fin 5) (n : Fin 17), (embedded.getHalfword (cell true k.val n.val)).setWidth 64 =
    BitVec.ofNat 64 (RankedWords.suffixWays true (k.val+1) n.val) := by decide +kernel

theorem half (s : MachineState) (p : Present s) (last : Bool) (k : Fin 5) (n : Fin 17) :
    (s.getHalfword (cell last k.val n.val)).setWidth 64=
      BitVec.ofNat 64 (RankedWords.suffixWays last (k.val+1) n.val) := by
  have eq : s.getHalfword (cell last k.val n.val)=embedded.getHalfword (cell last k.val n.val) := by
    unfold MachineState.getHalfword
    rw [p _ (bounds last k n).2.1]
  rw [eq]
  cases last
  · exact middle k n
  · exact terminal k n

theorem constants (s : MachineState) (p : Present s) : VerifyDecodeGate.Constants s := by
  refine ⟨(p _ (by decide)).trans ?_,(p _ (by decide)).trans ?_,
    (p _ (by decide)).trans ?_,(p _ (by decide)).trans ?_⟩ <;> decide +kernel
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeData
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeData.half
