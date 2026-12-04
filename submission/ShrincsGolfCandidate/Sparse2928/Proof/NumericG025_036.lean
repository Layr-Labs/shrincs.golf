import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericEnds
import ShrincsGolfCandidate.Sparse2928.Proof.NumericQuickKernel
namespace ShrincsGolfCandidate.Sparse2928.Numeric.G025_036
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 1500000
theorem p25 : WeightOK 16 25 (Data.p.getD 25 0)=true := by decide +kernel
theorem a25 : WeightOK 4 25 (Data.a.getD 25 0)=true := by decide +kernel
theorem e25 : TermOK 25 (Data.ends.getD 0 0)=true := by decide +kernel
def k25 : Nat→Bool := fun i=>fastK 25 i Data.p (Data.rows.getD 25 #[]) (Data.cols.getD 25 #[])
theorem ck250 : rangeCheck 0 6 k25=true := by decide +kernel
theorem ck256 : rangeCheck 6 6 k25=true := by decide +kernel
theorem ck2512 : rangeCheck 12 6 k25=true := by decide +kernel
theorem ck2518 : rangeCheck 18 6 k25=true := by decide +kernel
theorem ck2524 : rangeCheck 24 2 k25=true := by decide +kernel
theorem k25_ok : ∀i≤25,kernelOK 25 i Data.p (Data.rows.getD 25 #[]) (Data.cols.getD 25 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck250 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck256 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck2512 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck2518 (by omega) (by omega)
  exact checked_range ck2524 (by omega) (by omega)
theorem p26 : WeightOK 16 26 (Data.p.getD 26 0)=true := by decide +kernel
theorem a26 : WeightOK 4 26 (Data.a.getD 26 0)=true := by decide +kernel
theorem e26 : TermOK 26 (Data.ends.getD 0 0)=true := by decide +kernel
def k26 : Nat→Bool := fun i=>fastK 26 i Data.p (Data.rows.getD 26 #[]) (Data.cols.getD 26 #[])
theorem ck260 : rangeCheck 0 6 k26=true := by decide +kernel
theorem ck266 : rangeCheck 6 6 k26=true := by decide +kernel
theorem ck2612 : rangeCheck 12 6 k26=true := by decide +kernel
theorem ck2618 : rangeCheck 18 6 k26=true := by decide +kernel
theorem ck2624 : rangeCheck 24 3 k26=true := by decide +kernel
theorem k26_ok : ∀i≤26,kernelOK 26 i Data.p (Data.rows.getD 26 #[]) (Data.cols.getD 26 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck260 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck266 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck2612 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck2618 (by omega) (by omega)
  exact checked_range ck2624 (by omega) (by omega)
theorem p27 : WeightOK 16 27 (Data.p.getD 27 0)=true := by decide +kernel
theorem a27 : WeightOK 4 27 (Data.a.getD 27 0)=true := by decide +kernel
theorem e27 : TermOK 27 (Data.ends.getD 0 0)=true := by decide +kernel
def k27 : Nat→Bool := fun i=>fastK 27 i Data.p (Data.rows.getD 27 #[]) (Data.cols.getD 27 #[])
theorem ck270 : rangeCheck 0 6 k27=true := by decide +kernel
theorem ck276 : rangeCheck 6 6 k27=true := by decide +kernel
theorem ck2712 : rangeCheck 12 6 k27=true := by decide +kernel
theorem ck2718 : rangeCheck 18 6 k27=true := by decide +kernel
theorem ck2724 : rangeCheck 24 4 k27=true := by decide +kernel
theorem k27_ok : ∀i≤27,kernelOK 27 i Data.p (Data.rows.getD 27 #[]) (Data.cols.getD 27 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck270 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck276 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck2712 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck2718 (by omega) (by omega)
  exact checked_range ck2724 (by omega) (by omega)
theorem p28 : WeightOK 16 28 (Data.p.getD 28 0)=true := by decide +kernel
theorem a28 : WeightOK 4 28 (Data.a.getD 28 0)=true := by decide +kernel
theorem e28 : TermOK 28 (Data.ends.getD 0 0)=true := by decide +kernel
def k28 : Nat→Bool := fun i=>fastK 28 i Data.p (Data.rows.getD 28 #[]) (Data.cols.getD 28 #[])
theorem ck280 : rangeCheck 0 6 k28=true := by decide +kernel
theorem ck286 : rangeCheck 6 6 k28=true := by decide +kernel
theorem ck2812 : rangeCheck 12 6 k28=true := by decide +kernel
theorem ck2818 : rangeCheck 18 6 k28=true := by decide +kernel
theorem ck2824 : rangeCheck 24 5 k28=true := by decide +kernel
theorem k28_ok : ∀i≤28,kernelOK 28 i Data.p (Data.rows.getD 28 #[]) (Data.cols.getD 28 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck280 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck286 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck2812 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck2818 (by omega) (by omega)
  exact checked_range ck2824 (by omega) (by omega)
theorem p29 : WeightOK 16 29 (Data.p.getD 29 0)=true := by decide +kernel
theorem a29 : WeightOK 4 29 (Data.a.getD 29 0)=true := by decide +kernel
theorem e29 : TermOK 29 (Data.ends.getD 0 0)=true := by decide +kernel
def k29 : Nat→Bool := fun i=>fastK 29 i Data.p (Data.rows.getD 29 #[]) (Data.cols.getD 29 #[])
theorem ck290 : rangeCheck 0 6 k29=true := by decide +kernel
theorem ck296 : rangeCheck 6 6 k29=true := by decide +kernel
theorem ck2912 : rangeCheck 12 6 k29=true := by decide +kernel
theorem ck2918 : rangeCheck 18 6 k29=true := by decide +kernel
theorem ck2924 : rangeCheck 24 6 k29=true := by decide +kernel
theorem k29_ok : ∀i≤29,kernelOK 29 i Data.p (Data.rows.getD 29 #[]) (Data.cols.getD 29 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck290 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck296 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck2912 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck2918 (by omega) (by omega)
  exact checked_range ck2924 (by omega) (by omega)
theorem p30 : WeightOK 16 30 (Data.p.getD 30 0)=true := by decide +kernel
theorem a30 : WeightOK 4 30 (Data.a.getD 30 0)=true := by decide +kernel
theorem e30 : TermOK 30 (Data.ends.getD 0 0)=true := by decide +kernel
def k30 : Nat→Bool := fun i=>fastK 30 i Data.p (Data.rows.getD 30 #[]) (Data.cols.getD 30 #[])
theorem ck300 : rangeCheck 0 6 k30=true := by decide +kernel
theorem ck306 : rangeCheck 6 6 k30=true := by decide +kernel
theorem ck3012 : rangeCheck 12 6 k30=true := by decide +kernel
theorem ck3018 : rangeCheck 18 6 k30=true := by decide +kernel
theorem ck3024 : rangeCheck 24 6 k30=true := by decide +kernel
theorem ck3030 : rangeCheck 30 1 k30=true := by decide +kernel
theorem k30_ok : ∀i≤30,kernelOK 30 i Data.p (Data.rows.getD 30 #[]) (Data.cols.getD 30 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck300 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck306 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck3012 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck3018 (by omega) (by omega)
  by_cases h24 : i<30
  · exact checked_range ck3024 (by omega) (by omega)
  exact checked_range ck3030 (by omega) (by omega)
theorem p31 : WeightOK 16 31 (Data.p.getD 31 0)=true := by decide +kernel
theorem a31 : WeightOK 4 31 (Data.a.getD 31 0)=true := by decide +kernel
theorem e31 : TermOK 31 (Data.ends.getD 0 0)=true := by decide +kernel
def k31 : Nat→Bool := fun i=>fastK 31 i Data.p (Data.rows.getD 31 #[]) (Data.cols.getD 31 #[])
theorem ck310 : rangeCheck 0 6 k31=true := by decide +kernel
theorem ck316 : rangeCheck 6 6 k31=true := by decide +kernel
theorem ck3112 : rangeCheck 12 6 k31=true := by decide +kernel
theorem ck3118 : rangeCheck 18 6 k31=true := by decide +kernel
theorem ck3124 : rangeCheck 24 6 k31=true := by decide +kernel
theorem ck3130 : rangeCheck 30 2 k31=true := by decide +kernel
theorem k31_ok : ∀i≤31,kernelOK 31 i Data.p (Data.rows.getD 31 #[]) (Data.cols.getD 31 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck310 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck316 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck3112 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck3118 (by omega) (by omega)
  by_cases h24 : i<30
  · exact checked_range ck3124 (by omega) (by omega)
  exact checked_range ck3130 (by omega) (by omega)
theorem p32 : WeightOK 16 32 (Data.p.getD 32 0)=true := by decide +kernel
theorem a32 : WeightOK 4 32 (Data.a.getD 32 0)=true := by decide +kernel
theorem e32 : TermOK 32 (Data.ends.getD 0 0)=true := by decide +kernel
def k32 : Nat→Bool := fun i=>fastK 32 i Data.p (Data.rows.getD 32 #[]) (Data.cols.getD 32 #[])
theorem ck320 : rangeCheck 0 6 k32=true := by decide +kernel
theorem ck326 : rangeCheck 6 6 k32=true := by decide +kernel
theorem ck3212 : rangeCheck 12 6 k32=true := by decide +kernel
theorem ck3218 : rangeCheck 18 6 k32=true := by decide +kernel
theorem ck3224 : rangeCheck 24 6 k32=true := by decide +kernel
theorem ck3230 : rangeCheck 30 3 k32=true := by decide +kernel
theorem k32_ok : ∀i≤32,kernelOK 32 i Data.p (Data.rows.getD 32 #[]) (Data.cols.getD 32 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck320 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck326 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck3212 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck3218 (by omega) (by omega)
  by_cases h24 : i<30
  · exact checked_range ck3224 (by omega) (by omega)
  exact checked_range ck3230 (by omega) (by omega)
theorem p33 : WeightOK 16 33 (Data.p.getD 33 0)=true := by decide +kernel
theorem a33 : WeightOK 4 33 (Data.a.getD 33 0)=true := by decide +kernel
theorem e33 : TermOK 33 (Data.ends.getD 0 0)=true := by decide +kernel
def k33 : Nat→Bool := fun i=>fastK 33 i Data.p (Data.rows.getD 33 #[]) (Data.cols.getD 33 #[])
theorem ck330 : rangeCheck 0 6 k33=true := by decide +kernel
theorem ck336 : rangeCheck 6 6 k33=true := by decide +kernel
theorem ck3312 : rangeCheck 12 6 k33=true := by decide +kernel
theorem ck3318 : rangeCheck 18 6 k33=true := by decide +kernel
theorem ck3324 : rangeCheck 24 6 k33=true := by decide +kernel
theorem ck3330 : rangeCheck 30 4 k33=true := by decide +kernel
theorem k33_ok : ∀i≤33,kernelOK 33 i Data.p (Data.rows.getD 33 #[]) (Data.cols.getD 33 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck330 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck336 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck3312 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck3318 (by omega) (by omega)
  by_cases h24 : i<30
  · exact checked_range ck3324 (by omega) (by omega)
  exact checked_range ck3330 (by omega) (by omega)
theorem p34 : WeightOK 16 34 (Data.p.getD 34 0)=true := by decide +kernel
theorem a34 : WeightOK 4 34 (Data.a.getD 34 0)=true := by decide +kernel
theorem e34 : TermOK 34 (Data.ends.getD 0 0)=true := by decide +kernel
def k34 : Nat→Bool := fun i=>fastK 34 i Data.p (Data.rows.getD 34 #[]) (Data.cols.getD 34 #[])
theorem ck340 : rangeCheck 0 6 k34=true := by decide +kernel
theorem ck346 : rangeCheck 6 6 k34=true := by decide +kernel
theorem ck3412 : rangeCheck 12 6 k34=true := by decide +kernel
theorem ck3418 : rangeCheck 18 6 k34=true := by decide +kernel
theorem ck3424 : rangeCheck 24 6 k34=true := by decide +kernel
theorem ck3430 : rangeCheck 30 5 k34=true := by decide +kernel
theorem k34_ok : ∀i≤34,kernelOK 34 i Data.p (Data.rows.getD 34 #[]) (Data.cols.getD 34 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck340 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck346 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck3412 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck3418 (by omega) (by omega)
  by_cases h24 : i<30
  · exact checked_range ck3424 (by omega) (by omega)
  exact checked_range ck3430 (by omega) (by omega)
theorem p35 : WeightOK 16 35 (Data.p.getD 35 0)=true := by decide +kernel
theorem a35 : WeightOK 4 35 (Data.a.getD 35 0)=true := by decide +kernel
theorem e35 : TermOK 35 (Data.ends.getD 0 0)=true := by decide +kernel
def k35 : Nat→Bool := fun i=>fastK 35 i Data.p (Data.rows.getD 35 #[]) (Data.cols.getD 35 #[])
theorem ck350 : rangeCheck 0 6 k35=true := by decide +kernel
theorem ck356 : rangeCheck 6 6 k35=true := by decide +kernel
theorem ck3512 : rangeCheck 12 6 k35=true := by decide +kernel
theorem ck3518 : rangeCheck 18 6 k35=true := by decide +kernel
theorem ck3524 : rangeCheck 24 6 k35=true := by decide +kernel
theorem ck3530 : rangeCheck 30 6 k35=true := by decide +kernel
theorem k35_ok : ∀i≤35,kernelOK 35 i Data.p (Data.rows.getD 35 #[]) (Data.cols.getD 35 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck350 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck356 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck3512 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck3518 (by omega) (by omega)
  by_cases h24 : i<30
  · exact checked_range ck3524 (by omega) (by omega)
  exact checked_range ck3530 (by omega) (by omega)
theorem p36 : WeightOK 16 36 (Data.p.getD 36 0)=true := by decide +kernel
theorem a36 : WeightOK 4 36 (Data.a.getD 36 0)=true := by decide +kernel
theorem e36 : TermOK 36 (Data.ends.getD 0 0)=true := by decide +kernel
def k36 : Nat→Bool := fun i=>fastK 36 i Data.p (Data.rows.getD 36 #[]) (Data.cols.getD 36 #[])
theorem ck360 : rangeCheck 0 6 k36=true := by decide +kernel
theorem ck366 : rangeCheck 6 6 k36=true := by decide +kernel
theorem ck3612 : rangeCheck 12 6 k36=true := by decide +kernel
theorem ck3618 : rangeCheck 18 6 k36=true := by decide +kernel
theorem ck3624 : rangeCheck 24 6 k36=true := by decide +kernel
theorem ck3630 : rangeCheck 30 6 k36=true := by decide +kernel
theorem ck3636 : rangeCheck 36 1 k36=true := by decide +kernel
theorem k36_ok : ∀i≤36,kernelOK 36 i Data.p (Data.rows.getD 36 #[]) (Data.cols.getD 36 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<6
  · exact checked_range ck360 (by omega) (by omega)
  by_cases h6 : i<12
  · exact checked_range ck366 (by omega) (by omega)
  by_cases h12 : i<18
  · exact checked_range ck3612 (by omega) (by omega)
  by_cases h18 : i<24
  · exact checked_range ck3618 (by omega) (by omega)
  by_cases h24 : i<30
  · exact checked_range ck3624 (by omega) (by omega)
  by_cases h30 : i<36
  · exact checked_range ck3630 (by omega) (by omega)
  exact checked_range ck3636 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.G025_036
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.G025_036.k36_ok
