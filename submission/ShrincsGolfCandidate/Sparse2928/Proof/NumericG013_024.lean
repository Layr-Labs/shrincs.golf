import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericEnds
import ShrincsGolfCandidate.Sparse2928.Proof.NumericQuickKernel
namespace ShrincsGolfCandidate.Sparse2928.Numeric.G013_024
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 1500000
theorem p13 : WeightOK 16 13 (Data.p.getD 13 0)=true := by decide +kernel
theorem a13 : WeightOK 4 13 (Data.a.getD 13 0)=true := by decide +kernel
theorem e13 : TermOK 13 (Data.ends.getD 0 0)=true := by decide +kernel
def k13 : Nat→Bool := fun i=>fastK 13 i Data.p (Data.rows.getD 13 #[]) (Data.cols.getD 13 #[])
theorem ck130 : rangeCheck 0 6 k13=true := by decide +kernel
theorem ck136 : rangeCheck 6 6 k13=true := by decide +kernel
theorem ck1312 : rangeCheck 12 2 k13=true := by decide +kernel
theorem k13_ok : ∀i≤13,kernelOK 13 i Data.p (Data.rows.getD 13 #[]) (Data.cols.getD 13 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck130 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck136 (by omega) (by omega)
  exact checked_range ck1312 (by omega) (by omega)
theorem p14 : WeightOK 16 14 (Data.p.getD 14 0)=true := by decide +kernel
theorem a14 : WeightOK 4 14 (Data.a.getD 14 0)=true := by decide +kernel
theorem e14 : TermOK 14 (Data.ends.getD 0 0)=true := by decide +kernel
def k14 : Nat→Bool := fun i=>fastK 14 i Data.p (Data.rows.getD 14 #[]) (Data.cols.getD 14 #[])
theorem ck140 : rangeCheck 0 6 k14=true := by decide +kernel
theorem ck146 : rangeCheck 6 6 k14=true := by decide +kernel
theorem ck1412 : rangeCheck 12 3 k14=true := by decide +kernel
theorem k14_ok : ∀i≤14,kernelOK 14 i Data.p (Data.rows.getD 14 #[]) (Data.cols.getD 14 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck140 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck146 (by omega) (by omega)
  exact checked_range ck1412 (by omega) (by omega)
theorem p15 : WeightOK 16 15 (Data.p.getD 15 0)=true := by decide +kernel
theorem a15 : WeightOK 4 15 (Data.a.getD 15 0)=true := by decide +kernel
theorem e15 : TermOK 15 (Data.ends.getD 0 0)=true := by decide +kernel
def k15 : Nat→Bool := fun i=>fastK 15 i Data.p (Data.rows.getD 15 #[]) (Data.cols.getD 15 #[])
theorem ck150 : rangeCheck 0 6 k15=true := by decide +kernel
theorem ck156 : rangeCheck 6 6 k15=true := by decide +kernel
theorem ck1512 : rangeCheck 12 4 k15=true := by decide +kernel
theorem k15_ok : ∀i≤15,kernelOK 15 i Data.p (Data.rows.getD 15 #[]) (Data.cols.getD 15 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck150 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck156 (by omega) (by omega)
  exact checked_range ck1512 (by omega) (by omega)
theorem p16 : WeightOK 16 16 (Data.p.getD 16 0)=true := by decide +kernel
theorem a16 : WeightOK 4 16 (Data.a.getD 16 0)=true := by decide +kernel
theorem e16 : TermOK 16 (Data.ends.getD 0 0)=true := by decide +kernel
def k16 : Nat→Bool := fun i=>fastK 16 i Data.p (Data.rows.getD 16 #[]) (Data.cols.getD 16 #[])
theorem ck160 : rangeCheck 0 6 k16=true := by decide +kernel
theorem ck166 : rangeCheck 6 6 k16=true := by decide +kernel
theorem ck1612 : rangeCheck 12 5 k16=true := by decide +kernel
theorem k16_ok : ∀i≤16,kernelOK 16 i Data.p (Data.rows.getD 16 #[]) (Data.cols.getD 16 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck160 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck166 (by omega) (by omega)
  exact checked_range ck1612 (by omega) (by omega)
theorem p17 : WeightOK 16 17 (Data.p.getD 17 0)=true := by decide +kernel
theorem a17 : WeightOK 4 17 (Data.a.getD 17 0)=true := by decide +kernel
theorem e17 : TermOK 17 (Data.ends.getD 0 0)=true := by decide +kernel
def k17 : Nat→Bool := fun i=>fastK 17 i Data.p (Data.rows.getD 17 #[]) (Data.cols.getD 17 #[])
theorem ck170 : rangeCheck 0 6 k17=true := by decide +kernel
theorem ck176 : rangeCheck 6 6 k17=true := by decide +kernel
theorem ck1712 : rangeCheck 12 6 k17=true := by decide +kernel
theorem k17_ok : ∀i≤17,kernelOK 17 i Data.p (Data.rows.getD 17 #[]) (Data.cols.getD 17 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck170 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck176 (by omega) (by omega)
  exact checked_range ck1712 (by omega) (by omega)
theorem p18 : WeightOK 16 18 (Data.p.getD 18 0)=true := by decide +kernel
theorem a18 : WeightOK 4 18 (Data.a.getD 18 0)=true := by decide +kernel
theorem e18 : TermOK 18 (Data.ends.getD 0 0)=true := by decide +kernel
def k18 : Nat→Bool := fun i=>fastK 18 i Data.p (Data.rows.getD 18 #[]) (Data.cols.getD 18 #[])
theorem ck180 : rangeCheck 0 6 k18=true := by decide +kernel
theorem ck186 : rangeCheck 6 6 k18=true := by decide +kernel
theorem ck1812 : rangeCheck 12 6 k18=true := by decide +kernel
theorem ck1818 : rangeCheck 18 1 k18=true := by decide +kernel
theorem k18_ok : ∀i≤18,kernelOK 18 i Data.p (Data.rows.getD 18 #[]) (Data.cols.getD 18 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck180 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck186 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck1812 (by omega) (by omega)
  exact checked_range ck1818 (by omega) (by omega)
theorem p19 : WeightOK 16 19 (Data.p.getD 19 0)=true := by decide +kernel
theorem a19 : WeightOK 4 19 (Data.a.getD 19 0)=true := by decide +kernel
theorem e19 : TermOK 19 (Data.ends.getD 0 0)=true := by decide +kernel
def k19 : Nat→Bool := fun i=>fastK 19 i Data.p (Data.rows.getD 19 #[]) (Data.cols.getD 19 #[])
theorem ck190 : rangeCheck 0 6 k19=true := by decide +kernel
theorem ck196 : rangeCheck 6 6 k19=true := by decide +kernel
theorem ck1912 : rangeCheck 12 6 k19=true := by decide +kernel
theorem ck1918 : rangeCheck 18 2 k19=true := by decide +kernel
theorem k19_ok : ∀i≤19,kernelOK 19 i Data.p (Data.rows.getD 19 #[]) (Data.cols.getD 19 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck190 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck196 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck1912 (by omega) (by omega)
  exact checked_range ck1918 (by omega) (by omega)
theorem p20 : WeightOK 16 20 (Data.p.getD 20 0)=true := by decide +kernel
theorem a20 : WeightOK 4 20 (Data.a.getD 20 0)=true := by decide +kernel
theorem e20 : TermOK 20 (Data.ends.getD 0 0)=true := by decide +kernel
def k20 : Nat→Bool := fun i=>fastK 20 i Data.p (Data.rows.getD 20 #[]) (Data.cols.getD 20 #[])
theorem ck200 : rangeCheck 0 6 k20=true := by decide +kernel
theorem ck206 : rangeCheck 6 6 k20=true := by decide +kernel
theorem ck2012 : rangeCheck 12 6 k20=true := by decide +kernel
theorem ck2018 : rangeCheck 18 3 k20=true := by decide +kernel
theorem k20_ok : ∀i≤20,kernelOK 20 i Data.p (Data.rows.getD 20 #[]) (Data.cols.getD 20 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck200 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck206 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck2012 (by omega) (by omega)
  exact checked_range ck2018 (by omega) (by omega)
theorem p21 : WeightOK 16 21 (Data.p.getD 21 0)=true := by decide +kernel
theorem a21 : WeightOK 4 21 (Data.a.getD 21 0)=true := by decide +kernel
theorem e21 : TermOK 21 (Data.ends.getD 0 0)=true := by decide +kernel
def k21 : Nat→Bool := fun i=>fastK 21 i Data.p (Data.rows.getD 21 #[]) (Data.cols.getD 21 #[])
theorem ck210 : rangeCheck 0 6 k21=true := by decide +kernel
theorem ck216 : rangeCheck 6 6 k21=true := by decide +kernel
theorem ck2112 : rangeCheck 12 6 k21=true := by decide +kernel
theorem ck2118 : rangeCheck 18 4 k21=true := by decide +kernel
theorem k21_ok : ∀i≤21,kernelOK 21 i Data.p (Data.rows.getD 21 #[]) (Data.cols.getD 21 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck210 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck216 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck2112 (by omega) (by omega)
  exact checked_range ck2118 (by omega) (by omega)
theorem p22 : WeightOK 16 22 (Data.p.getD 22 0)=true := by decide +kernel
theorem a22 : WeightOK 4 22 (Data.a.getD 22 0)=true := by decide +kernel
theorem e22 : TermOK 22 (Data.ends.getD 0 0)=true := by decide +kernel
def k22 : Nat→Bool := fun i=>fastK 22 i Data.p (Data.rows.getD 22 #[]) (Data.cols.getD 22 #[])
theorem ck220 : rangeCheck 0 6 k22=true := by decide +kernel
theorem ck226 : rangeCheck 6 6 k22=true := by decide +kernel
theorem ck2212 : rangeCheck 12 6 k22=true := by decide +kernel
theorem ck2218 : rangeCheck 18 5 k22=true := by decide +kernel
theorem k22_ok : ∀i≤22,kernelOK 22 i Data.p (Data.rows.getD 22 #[]) (Data.cols.getD 22 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck220 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck226 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck2212 (by omega) (by omega)
  exact checked_range ck2218 (by omega) (by omega)
theorem p23 : WeightOK 16 23 (Data.p.getD 23 0)=true := by decide +kernel
theorem a23 : WeightOK 4 23 (Data.a.getD 23 0)=true := by decide +kernel
theorem e23 : TermOK 23 (Data.ends.getD 0 0)=true := by decide +kernel
def k23 : Nat→Bool := fun i=>fastK 23 i Data.p (Data.rows.getD 23 #[]) (Data.cols.getD 23 #[])
theorem ck230 : rangeCheck 0 6 k23=true := by decide +kernel
theorem ck236 : rangeCheck 6 6 k23=true := by decide +kernel
theorem ck2312 : rangeCheck 12 6 k23=true := by decide +kernel
theorem ck2318 : rangeCheck 18 6 k23=true := by decide +kernel
theorem k23_ok : ∀i≤23,kernelOK 23 i Data.p (Data.rows.getD 23 #[]) (Data.cols.getD 23 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck230 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck236 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck2312 (by omega) (by omega)
  exact checked_range ck2318 (by omega) (by omega)
theorem p24 : WeightOK 16 24 (Data.p.getD 24 0)=true := by decide +kernel
theorem a24 : WeightOK 4 24 (Data.a.getD 24 0)=true := by decide +kernel
theorem e24 : TermOK 24 (Data.ends.getD 0 0)=true := by decide +kernel
def k24 : Nat→Bool := fun i=>fastK 24 i Data.p (Data.rows.getD 24 #[]) (Data.cols.getD 24 #[])
theorem ck240 : rangeCheck 0 6 k24=true := by decide +kernel
theorem ck246 : rangeCheck 6 6 k24=true := by decide +kernel
theorem ck2412 : rangeCheck 12 6 k24=true := by decide +kernel
theorem ck2418 : rangeCheck 18 6 k24=true := by decide +kernel
theorem ck2424 : rangeCheck 24 1 k24=true := by decide +kernel
theorem k24_ok : ∀i≤24,kernelOK 24 i Data.p (Data.rows.getD 24 #[]) (Data.cols.getD 24 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck240 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck246 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck2412 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck2418 (by omega) (by omega)
  exact checked_range ck2424 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.G013_024
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.G013_024.k24_ok
