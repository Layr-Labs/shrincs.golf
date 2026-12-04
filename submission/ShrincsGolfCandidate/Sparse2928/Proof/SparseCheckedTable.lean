import ShrincsGolfCandidate.Sparse2928.Proof.SparseTableMeaning
import ShrincsGolfCandidate.Sparse2928.Proof.SparseMiddlePacked
import ShrincsGolfCandidate.Sparse2928.Proof.SparseTerminalPacked
namespace ShrincsGolfCandidate.Sparse2928
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem checkedTable : TableCert := by
  apply certificate_of_places
  · rw [←root_packed,middle_packed_equality];decide +kernel
  · rw [←root_packed,terminal_packed_equality];decide +kernel
end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.checkedTable
