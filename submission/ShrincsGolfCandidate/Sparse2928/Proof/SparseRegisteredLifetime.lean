import ShrincsGolfCandidate.Sparse2928.Proof.SparseSubsetBody
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePositionTail
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (average_eq_sum_binom binomPmf)
open Numeric Numeric.Forecast Numeric.SubsetPrice RationalUnits
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def matchingAt (x : Fin life→Position) (pos : Position) : Finset (Fin life) :=
  Finset.univ.filter (fun i=>x i=pos)
noncomputable def physicalCoverage (pos : Position) : ℚ :=
  umean (Fin life→Position) (fun x=>namedBody (I:=matchingAt x pos) pos)

theorem thinned_raw (cert : TableCert) (forecast : Forecast.Valid) (pos : Position) : physicalCoverage pos ≤ interp upper := by
  let F (q : Nat) := min 1 (interp (anchored q))
  have rat:=lifetime_forecast F anchored
    (fun q=>le_min (by norm_num) (interp_nonneg _)) (fun q=>min_le_left _ _)
    (fun q _=>min_le_right _ _)
  have hgen (d k : Nat) (t : Fin (d+1)) :
      umean (Fin k→Fin (d+1)) (fun x=>F (Finset.univ.filter fun i=>x i=t).card) =
      ∑ j∈Finset.range (k+1),binomPmf (1/((d+1:Nat):ℚ)) k j*F j := by
    have h:=uniform_digit (ι:=Fin k) (d:=d) t F
    rw [Fintype.card_fin] at h
    exact ((umean_inst _ _ (fun _=>rfl)).trans h).trans (average_eq_sum_binom _ _ _)
  calc
    _ ≤ umean (Fin life→Position) (fun x=>F (matchingAt x pos).card) := by
      apply umean_mono;intro x;exact subset_body cert forecast (matchingAt x pos) pos
    _ = _ := hgen (68719476735 : Nat) life pos
    _ ≤ _ := rat


theorem registered_gate_2928_from_table (cert : TableCert) (forecast : Forecast.Valid) (pos : Position) :
    ((DigestGate.copies:ℚ)*(DigestGate.radix DigestGate.layout)/(2^256:ℚ))*physicalCoverage pos ≤ 1/(2^128:ℚ) := by
  calc
    _ ≤ ((DigestGate.copies:ℚ)*(DigestGate.radix DigestGate.layout)/(2^256:ℚ))*interp upper :=
      mul_le_mul_of_nonneg_left (thinned_raw cert forecast pos) (by positivity)
    _ ≤ _ := by rw [checked_upper,show DigestGate.radix DigestGate.layout=97373664596457474522681579143139891314402200125440000000000 by decide +kernel];norm_num [interp,unit,DigestGate.copies]
end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.registered_gate_2928_from_table
