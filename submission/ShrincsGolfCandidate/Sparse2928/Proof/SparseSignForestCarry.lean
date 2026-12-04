import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestCarryCore
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerPrepared
namespace ShrincsGolfCandidate.Sparse2928.SignForestEnter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
theorem run_carry (answer : Tape) (i : Nat) (sk : SecretKey) (m : Message) :
    let input:=SignFront.loaded sk m
    let random:=_root_.Sparse2928.nonceOf (answer i (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m))
    let found:=SignDigestSearch.scan answer m random (i+1) 0 (2^25)
    ∃ k c t, Trace Images.signImage answer i input k c (1+found.2) (1+found.2) t ∧ k≤28000+690*found.2 ∧
      c≤28000+690*found.2 ∧ found.2≤2^25 ∧ CarryPost t sk random found.1 :=
  of_fuel_carry answer i sk m (2^25) (by decide) (by decide) (SignFront.prepared_carry sk m)

end ShrincsGolfCandidate.Sparse2928.SignForestEnter
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestEnter.run_carry
