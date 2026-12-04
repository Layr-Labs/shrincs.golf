import ShrincsGolfCandidate.BigRung.GroupedScan
import ShrincsGolfCandidate.BigRung.GroupedWire
import ShrincsGolfCandidate.BigRung.GroupedTransfer
import ShrincsGolfCandidate.BigRung.Skeleton.Spec

namespace ShrincsGolfCandidate.BigRung.GroupedSpec
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Spec

def sizes : Sizes := ⟨3307⟩

/-- Reconstruct the old counters while checking all authentication paths. -/
def expand (msg : Message) (pk : PublicKey) (short : GroupedWire.Short) :
    Prog (Option GroupedWire.Long) :=
  match decodeSig frozen (GroupedWire.expand0 short) with
  | none => pure none
  | some p => do
    match ← scan msg p with
    | none => pure none
    | some (d,cs,top) =>
      pure (if top=pk then some (GroupedWire.expandWith short d cs) else none)

def programs := @GroupedTransfer.grouped Skeleton.sizes sizes Skeleton.Spec.program
  (fun w => some (GroupedWire.pack w)) expand

end ShrincsGolfCandidate.BigRung.GroupedSpec
