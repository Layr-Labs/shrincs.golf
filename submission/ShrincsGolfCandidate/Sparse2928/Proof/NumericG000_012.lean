import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericEnds
import ShrincsGolfCandidate.Sparse2928.Proof.NumericQuickKernel
namespace ShrincsGolfCandidate.Sparse2928.Numeric.G000_012
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 1500000
theorem p0 : WeightOK 16 0 (Data.p.getD 0 0)=true := by decide +kernel
theorem a0 : WeightOK 4 0 (Data.a.getD 0 0)=true := by decide +kernel
theorem e0 : TermOK 0 (Data.ends.getD 0 0)=true := by decide +kernel
def k0 : Nat→Bool := fun i=>fastK 0 i Data.p (Data.rows.getD 0 #[]) (Data.cols.getD 0 #[])
theorem ck00 : rangeCheck 0 1 k0=true := by decide +kernel
theorem k0_ok : ∀i≤0,kernelOK 0 i Data.p (Data.rows.getD 0 #[]) (Data.cols.getD 0 #[])=true := by
  intro i hi
  rw [kernel_fast]
  exact checked_range ck00 (by omega) (by omega)
theorem p1 : WeightOK 16 1 (Data.p.getD 1 0)=true := by decide +kernel
theorem a1 : WeightOK 4 1 (Data.a.getD 1 0)=true := by decide +kernel
theorem e1 : TermOK 1 (Data.ends.getD 0 0)=true := by decide +kernel
def k1 : Nat→Bool := fun i=>fastK 1 i Data.p (Data.rows.getD 1 #[]) (Data.cols.getD 1 #[])
theorem ck10 : rangeCheck 0 2 k1=true := by decide +kernel
theorem k1_ok : ∀i≤1,kernelOK 1 i Data.p (Data.rows.getD 1 #[]) (Data.cols.getD 1 #[])=true := by
  intro i hi
  rw [kernel_fast]
  exact checked_range ck10 (by omega) (by omega)
theorem p2 : WeightOK 16 2 (Data.p.getD 2 0)=true := by decide +kernel
theorem a2 : WeightOK 4 2 (Data.a.getD 2 0)=true := by decide +kernel
theorem e2 : TermOK 2 (Data.ends.getD 0 0)=true := by decide +kernel
def k2 : Nat→Bool := fun i=>fastK 2 i Data.p (Data.rows.getD 2 #[]) (Data.cols.getD 2 #[])
theorem ck20 : rangeCheck 0 3 k2=true := by decide +kernel
theorem k2_ok : ∀i≤2,kernelOK 2 i Data.p (Data.rows.getD 2 #[]) (Data.cols.getD 2 #[])=true := by
  intro i hi
  rw [kernel_fast]
  exact checked_range ck20 (by omega) (by omega)
theorem p3 : WeightOK 16 3 (Data.p.getD 3 0)=true := by decide +kernel
theorem a3 : WeightOK 4 3 (Data.a.getD 3 0)=true := by decide +kernel
theorem e3 : TermOK 3 (Data.ends.getD 0 0)=true := by decide +kernel
def k3 : Nat→Bool := fun i=>fastK 3 i Data.p (Data.rows.getD 3 #[]) (Data.cols.getD 3 #[])
theorem ck30 : rangeCheck 0 4 k3=true := by decide +kernel
theorem k3_ok : ∀i≤3,kernelOK 3 i Data.p (Data.rows.getD 3 #[]) (Data.cols.getD 3 #[])=true := by
  intro i hi
  rw [kernel_fast]
  exact checked_range ck30 (by omega) (by omega)
theorem p4 : WeightOK 16 4 (Data.p.getD 4 0)=true := by decide +kernel
theorem a4 : WeightOK 4 4 (Data.a.getD 4 0)=true := by decide +kernel
theorem e4 : TermOK 4 (Data.ends.getD 0 0)=true := by decide +kernel
def k4 : Nat→Bool := fun i=>fastK 4 i Data.p (Data.rows.getD 4 #[]) (Data.cols.getD 4 #[])
theorem ck40 : rangeCheck 0 5 k4=true := by decide +kernel
theorem k4_ok : ∀i≤4,kernelOK 4 i Data.p (Data.rows.getD 4 #[]) (Data.cols.getD 4 #[])=true := by
  intro i hi
  rw [kernel_fast]
  exact checked_range ck40 (by omega) (by omega)
theorem p5 : WeightOK 16 5 (Data.p.getD 5 0)=true := by decide +kernel
theorem a5 : WeightOK 4 5 (Data.a.getD 5 0)=true := by decide +kernel
theorem e5 : TermOK 5 (Data.ends.getD 0 0)=true := by decide +kernel
def k5 : Nat→Bool := fun i=>fastK 5 i Data.p (Data.rows.getD 5 #[]) (Data.cols.getD 5 #[])
theorem ck50 : rangeCheck 0 6 k5=true := by decide +kernel
theorem k5_ok : ∀i≤5,kernelOK 5 i Data.p (Data.rows.getD 5 #[]) (Data.cols.getD 5 #[])=true := by
  intro i hi
  rw [kernel_fast]
  exact checked_range ck50 (by omega) (by omega)
theorem p6 : WeightOK 16 6 (Data.p.getD 6 0)=true := by decide +kernel
theorem a6 : WeightOK 4 6 (Data.a.getD 6 0)=true := by decide +kernel
theorem e6 : TermOK 6 (Data.ends.getD 0 0)=true := by decide +kernel
def k6 : Nat→Bool := fun i=>fastK 6 i Data.p (Data.rows.getD 6 #[]) (Data.cols.getD 6 #[])
theorem ck60 : rangeCheck 0 6 k6=true := by decide +kernel
theorem ck66 : rangeCheck 6 1 k6=true := by decide +kernel
theorem k6_ok : ∀i≤6,kernelOK 6 i Data.p (Data.rows.getD 6 #[]) (Data.cols.getD 6 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck60 (by omega) (by omega)
  exact checked_range ck66 (by omega) (by omega)
theorem p7 : WeightOK 16 7 (Data.p.getD 7 0)=true := by decide +kernel
theorem a7 : WeightOK 4 7 (Data.a.getD 7 0)=true := by decide +kernel
theorem e7 : TermOK 7 (Data.ends.getD 0 0)=true := by decide +kernel
def k7 : Nat→Bool := fun i=>fastK 7 i Data.p (Data.rows.getD 7 #[]) (Data.cols.getD 7 #[])
theorem ck70 : rangeCheck 0 6 k7=true := by decide +kernel
theorem ck76 : rangeCheck 6 2 k7=true := by decide +kernel
theorem k7_ok : ∀i≤7,kernelOK 7 i Data.p (Data.rows.getD 7 #[]) (Data.cols.getD 7 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck70 (by omega) (by omega)
  exact checked_range ck76 (by omega) (by omega)
theorem p8 : WeightOK 16 8 (Data.p.getD 8 0)=true := by decide +kernel
theorem a8 : WeightOK 4 8 (Data.a.getD 8 0)=true := by decide +kernel
theorem e8 : TermOK 8 (Data.ends.getD 0 0)=true := by decide +kernel
def k8 : Nat→Bool := fun i=>fastK 8 i Data.p (Data.rows.getD 8 #[]) (Data.cols.getD 8 #[])
theorem ck80 : rangeCheck 0 6 k8=true := by decide +kernel
theorem ck86 : rangeCheck 6 3 k8=true := by decide +kernel
theorem k8_ok : ∀i≤8,kernelOK 8 i Data.p (Data.rows.getD 8 #[]) (Data.cols.getD 8 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck80 (by omega) (by omega)
  exact checked_range ck86 (by omega) (by omega)
theorem p9 : WeightOK 16 9 (Data.p.getD 9 0)=true := by decide +kernel
theorem a9 : WeightOK 4 9 (Data.a.getD 9 0)=true := by decide +kernel
theorem e9 : TermOK 9 (Data.ends.getD 0 0)=true := by decide +kernel
def k9 : Nat→Bool := fun i=>fastK 9 i Data.p (Data.rows.getD 9 #[]) (Data.cols.getD 9 #[])
theorem ck90 : rangeCheck 0 6 k9=true := by decide +kernel
theorem ck96 : rangeCheck 6 4 k9=true := by decide +kernel
theorem k9_ok : ∀i≤9,kernelOK 9 i Data.p (Data.rows.getD 9 #[]) (Data.cols.getD 9 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck90 (by omega) (by omega)
  exact checked_range ck96 (by omega) (by omega)
theorem p10 : WeightOK 16 10 (Data.p.getD 10 0)=true := by decide +kernel
theorem a10 : WeightOK 4 10 (Data.a.getD 10 0)=true := by decide +kernel
theorem e10 : TermOK 10 (Data.ends.getD 0 0)=true := by decide +kernel
def k10 : Nat→Bool := fun i=>fastK 10 i Data.p (Data.rows.getD 10 #[]) (Data.cols.getD 10 #[])
theorem ck100 : rangeCheck 0 6 k10=true := by decide +kernel
theorem ck106 : rangeCheck 6 5 k10=true := by decide +kernel
theorem k10_ok : ∀i≤10,kernelOK 10 i Data.p (Data.rows.getD 10 #[]) (Data.cols.getD 10 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck100 (by omega) (by omega)
  exact checked_range ck106 (by omega) (by omega)
theorem p11 : WeightOK 16 11 (Data.p.getD 11 0)=true := by decide +kernel
theorem a11 : WeightOK 4 11 (Data.a.getD 11 0)=true := by decide +kernel
theorem e11 : TermOK 11 (Data.ends.getD 0 0)=true := by decide +kernel
def k11 : Nat→Bool := fun i=>fastK 11 i Data.p (Data.rows.getD 11 #[]) (Data.cols.getD 11 #[])
theorem ck110 : rangeCheck 0 6 k11=true := by decide +kernel
theorem ck116 : rangeCheck 6 6 k11=true := by decide +kernel
theorem k11_ok : ∀i≤11,kernelOK 11 i Data.p (Data.rows.getD 11 #[]) (Data.cols.getD 11 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck110 (by omega) (by omega)
  exact checked_range ck116 (by omega) (by omega)
theorem p12 : WeightOK 16 12 (Data.p.getD 12 0)=true := by decide +kernel
theorem a12 : WeightOK 4 12 (Data.a.getD 12 0)=true := by decide +kernel
theorem e12 : TermOK 12 (Data.ends.getD 0 0)=true := by decide +kernel
def k12 : Nat→Bool := fun i=>fastK 12 i Data.p (Data.rows.getD 12 #[]) (Data.cols.getD 12 #[])
theorem ck120 : rangeCheck 0 6 k12=true := by decide +kernel
theorem ck126 : rangeCheck 6 6 k12=true := by decide +kernel
theorem ck1212 : rangeCheck 12 1 k12=true := by decide +kernel
theorem k12_ok : ∀i≤12,kernelOK 12 i Data.p (Data.rows.getD 12 #[]) (Data.cols.getD 12 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck120 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck126 (by omega) (by omega)
  exact checked_range ck1212 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.G000_012
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.G000_012.k12_ok
