import ShrincsGolfCandidate.Sparse2928.Proof.SparseRawCoverage
import ShrincsGolfCandidate.Sparse2928.Proof.SparseCheckedTable
import ShrincsGolfCandidate.Sparse2928.Proof.SparseForecastActual
namespace ShrincsGolfCandidate.Sparse2928.SampleTape

theorem registered_gate_2928 (pos : Position) :
    ((DigestGate.copies:ℚ)*(DigestGate.radix DigestGate.layout)/(2^256:ℚ))*rawCoverage pos ≤ 1/(2^128:ℚ) :=
  actual_registered_from_table checkedTable Numeric.Forecast.checked pos

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.registered_gate_2928
