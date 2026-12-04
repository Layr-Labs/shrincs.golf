import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericEnds
import ShrincsGolfCandidate.Sparse2928.Proof.NumericQuickKernel
namespace ShrincsGolfCandidate.Sparse2928.Numeric.G037_048
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 1500000
theorem p37 : WeightOK 16 37 (Data.p.getD 37 0)=true := by decide +kernel
theorem a37 : WeightOK 4 37 (Data.a.getD 37 0)=true := by decide +kernel
theorem e37 : TermOK 37 (Data.ends.getD 0 0)=true := by decide +kernel
def k37 : Nat→Bool := fun i=>fastK 37 i Data.p (Data.rows.getD 37 #[]) (Data.cols.getD 37 #[])
theorem ck370 : rangeCheck 0 3 k37=true := by decide +kernel
theorem ck373 : rangeCheck 3 3 k37=true := by decide +kernel
theorem ck376 : rangeCheck 6 3 k37=true := by decide +kernel
theorem ck379 : rangeCheck 9 3 k37=true := by decide +kernel
theorem ck3712 : rangeCheck 12 3 k37=true := by decide +kernel
theorem ck3715 : rangeCheck 15 3 k37=true := by decide +kernel
theorem ck3718 : rangeCheck 18 3 k37=true := by decide +kernel
theorem ck3721 : rangeCheck 21 3 k37=true := by decide +kernel
theorem ck3724 : rangeCheck 24 3 k37=true := by decide +kernel
theorem ck3727 : rangeCheck 27 3 k37=true := by decide +kernel
theorem ck3730 : rangeCheck 30 3 k37=true := by decide +kernel
theorem ck3733 : rangeCheck 33 3 k37=true := by decide +kernel
theorem ck3736 : rangeCheck 36 2 k37=true := by decide +kernel
theorem k37_ok : ∀i≤37,kernelOK 37 i Data.p (Data.rows.getD 37 #[]) (Data.cols.getD 37 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck370 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck373 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck376 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck379 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck3712 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck3715 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck3718 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck3721 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck3724 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck3727 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck3730 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck3733 (by omega) (by omega)
  exact checked_range ck3736 (by omega) (by omega)
theorem p38 : WeightOK 16 38 (Data.p.getD 38 0)=true := by decide +kernel
theorem a38 : WeightOK 4 38 (Data.a.getD 38 0)=true := by decide +kernel
theorem e38 : TermOK 38 (Data.ends.getD 0 0)=true := by decide +kernel
def k38 : Nat→Bool := fun i=>fastK 38 i Data.p (Data.rows.getD 38 #[]) (Data.cols.getD 38 #[])
theorem ck380 : rangeCheck 0 3 k38=true := by decide +kernel
theorem ck383 : rangeCheck 3 3 k38=true := by decide +kernel
theorem ck386 : rangeCheck 6 3 k38=true := by decide +kernel
theorem ck389 : rangeCheck 9 3 k38=true := by decide +kernel
theorem ck3812 : rangeCheck 12 3 k38=true := by decide +kernel
theorem ck3815 : rangeCheck 15 3 k38=true := by decide +kernel
theorem ck3818 : rangeCheck 18 3 k38=true := by decide +kernel
theorem ck3821 : rangeCheck 21 3 k38=true := by decide +kernel
theorem ck3824 : rangeCheck 24 3 k38=true := by decide +kernel
theorem ck3827 : rangeCheck 27 3 k38=true := by decide +kernel
theorem ck3830 : rangeCheck 30 3 k38=true := by decide +kernel
theorem ck3833 : rangeCheck 33 3 k38=true := by decide +kernel
theorem ck3836 : rangeCheck 36 3 k38=true := by decide +kernel
theorem k38_ok : ∀i≤38,kernelOK 38 i Data.p (Data.rows.getD 38 #[]) (Data.cols.getD 38 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck380 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck383 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck386 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck389 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck3812 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck3815 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck3818 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck3821 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck3824 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck3827 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck3830 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck3833 (by omega) (by omega)
  exact checked_range ck3836 (by omega) (by omega)
theorem p39 : WeightOK 16 39 (Data.p.getD 39 0)=true := by decide +kernel
theorem a39 : WeightOK 4 39 (Data.a.getD 39 0)=true := by decide +kernel
theorem e39 : TermOK 39 (Data.ends.getD 0 0)=true := by decide +kernel
def k39 : Nat→Bool := fun i=>fastK 39 i Data.p (Data.rows.getD 39 #[]) (Data.cols.getD 39 #[])
theorem ck390 : rangeCheck 0 3 k39=true := by decide +kernel
theorem ck393 : rangeCheck 3 3 k39=true := by decide +kernel
theorem ck396 : rangeCheck 6 3 k39=true := by decide +kernel
theorem ck399 : rangeCheck 9 3 k39=true := by decide +kernel
theorem ck3912 : rangeCheck 12 3 k39=true := by decide +kernel
theorem ck3915 : rangeCheck 15 3 k39=true := by decide +kernel
theorem ck3918 : rangeCheck 18 3 k39=true := by decide +kernel
theorem ck3921 : rangeCheck 21 3 k39=true := by decide +kernel
theorem ck3924 : rangeCheck 24 3 k39=true := by decide +kernel
theorem ck3927 : rangeCheck 27 3 k39=true := by decide +kernel
theorem ck3930 : rangeCheck 30 3 k39=true := by decide +kernel
theorem ck3933 : rangeCheck 33 3 k39=true := by decide +kernel
theorem ck3936 : rangeCheck 36 3 k39=true := by decide +kernel
theorem ck3939 : rangeCheck 39 1 k39=true := by decide +kernel
theorem k39_ok : ∀i≤39,kernelOK 39 i Data.p (Data.rows.getD 39 #[]) (Data.cols.getD 39 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck390 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck393 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck396 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck399 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck3912 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck3915 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck3918 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck3921 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck3924 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck3927 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck3930 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck3933 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck3936 (by omega) (by omega)
  exact checked_range ck3939 (by omega) (by omega)
theorem p40 : WeightOK 16 40 (Data.p.getD 40 0)=true := by decide +kernel
theorem a40 : WeightOK 4 40 (Data.a.getD 40 0)=true := by decide +kernel
theorem e40 : TermOK 40 (Data.ends.getD 0 0)=true := by decide +kernel
def k40 : Nat→Bool := fun i=>fastK 40 i Data.p (Data.rows.getD 40 #[]) (Data.cols.getD 40 #[])
theorem ck400 : rangeCheck 0 3 k40=true := by decide +kernel
theorem ck403 : rangeCheck 3 3 k40=true := by decide +kernel
theorem ck406 : rangeCheck 6 3 k40=true := by decide +kernel
theorem ck409 : rangeCheck 9 3 k40=true := by decide +kernel
theorem ck4012 : rangeCheck 12 3 k40=true := by decide +kernel
theorem ck4015 : rangeCheck 15 3 k40=true := by decide +kernel
theorem ck4018 : rangeCheck 18 3 k40=true := by decide +kernel
theorem ck4021 : rangeCheck 21 3 k40=true := by decide +kernel
theorem ck4024 : rangeCheck 24 3 k40=true := by decide +kernel
theorem ck4027 : rangeCheck 27 3 k40=true := by decide +kernel
theorem ck4030 : rangeCheck 30 3 k40=true := by decide +kernel
theorem ck4033 : rangeCheck 33 3 k40=true := by decide +kernel
theorem ck4036 : rangeCheck 36 3 k40=true := by decide +kernel
theorem ck4039 : rangeCheck 39 2 k40=true := by decide +kernel
theorem k40_ok : ∀i≤40,kernelOK 40 i Data.p (Data.rows.getD 40 #[]) (Data.cols.getD 40 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck400 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck403 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck406 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck409 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck4012 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck4015 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck4018 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck4021 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck4024 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck4027 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck4030 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck4033 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck4036 (by omega) (by omega)
  exact checked_range ck4039 (by omega) (by omega)
theorem p41 : WeightOK 16 41 (Data.p.getD 41 0)=true := by decide +kernel
theorem a41 : WeightOK 4 41 (Data.a.getD 41 0)=true := by decide +kernel
theorem e41 : TermOK 41 (Data.ends.getD 0 0)=true := by decide +kernel
def k41 : Nat→Bool := fun i=>fastK 41 i Data.p (Data.rows.getD 41 #[]) (Data.cols.getD 41 #[])
theorem ck410 : rangeCheck 0 3 k41=true := by decide +kernel
theorem ck413 : rangeCheck 3 3 k41=true := by decide +kernel
theorem ck416 : rangeCheck 6 3 k41=true := by decide +kernel
theorem ck419 : rangeCheck 9 3 k41=true := by decide +kernel
theorem ck4112 : rangeCheck 12 3 k41=true := by decide +kernel
theorem ck4115 : rangeCheck 15 3 k41=true := by decide +kernel
theorem ck4118 : rangeCheck 18 3 k41=true := by decide +kernel
theorem ck4121 : rangeCheck 21 3 k41=true := by decide +kernel
theorem ck4124 : rangeCheck 24 3 k41=true := by decide +kernel
theorem ck4127 : rangeCheck 27 3 k41=true := by decide +kernel
theorem ck4130 : rangeCheck 30 3 k41=true := by decide +kernel
theorem ck4133 : rangeCheck 33 3 k41=true := by decide +kernel
theorem ck4136 : rangeCheck 36 3 k41=true := by decide +kernel
theorem ck4139 : rangeCheck 39 3 k41=true := by decide +kernel
theorem k41_ok : ∀i≤41,kernelOK 41 i Data.p (Data.rows.getD 41 #[]) (Data.cols.getD 41 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck410 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck413 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck416 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck419 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck4112 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck4115 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck4118 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck4121 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck4124 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck4127 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck4130 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck4133 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck4136 (by omega) (by omega)
  exact checked_range ck4139 (by omega) (by omega)
theorem p42 : WeightOK 16 42 (Data.p.getD 42 0)=true := by decide +kernel
theorem a42 : WeightOK 4 42 (Data.a.getD 42 0)=true := by decide +kernel
theorem e42 : TermOK 42 (Data.ends.getD 0 0)=true := by decide +kernel
def k42 : Nat→Bool := fun i=>fastK 42 i Data.p (Data.rows.getD 42 #[]) (Data.cols.getD 42 #[])
theorem ck420 : rangeCheck 0 3 k42=true := by decide +kernel
theorem ck423 : rangeCheck 3 3 k42=true := by decide +kernel
theorem ck426 : rangeCheck 6 3 k42=true := by decide +kernel
theorem ck429 : rangeCheck 9 3 k42=true := by decide +kernel
theorem ck4212 : rangeCheck 12 3 k42=true := by decide +kernel
theorem ck4215 : rangeCheck 15 3 k42=true := by decide +kernel
theorem ck4218 : rangeCheck 18 3 k42=true := by decide +kernel
theorem ck4221 : rangeCheck 21 3 k42=true := by decide +kernel
theorem ck4224 : rangeCheck 24 3 k42=true := by decide +kernel
theorem ck4227 : rangeCheck 27 3 k42=true := by decide +kernel
theorem ck4230 : rangeCheck 30 3 k42=true := by decide +kernel
theorem ck4233 : rangeCheck 33 3 k42=true := by decide +kernel
theorem ck4236 : rangeCheck 36 3 k42=true := by decide +kernel
theorem ck4239 : rangeCheck 39 3 k42=true := by decide +kernel
theorem ck4242 : rangeCheck 42 1 k42=true := by decide +kernel
theorem k42_ok : ∀i≤42,kernelOK 42 i Data.p (Data.rows.getD 42 #[]) (Data.cols.getD 42 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck420 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck423 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck426 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck429 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck4212 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck4215 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck4218 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck4221 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck4224 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck4227 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck4230 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck4233 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck4236 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck4239 (by omega) (by omega)
  exact checked_range ck4242 (by omega) (by omega)
theorem p43 : WeightOK 16 43 (Data.p.getD 43 0)=true := by decide +kernel
theorem a43 : WeightOK 4 43 (Data.a.getD 43 0)=true := by decide +kernel
theorem e43 : TermOK 43 (Data.ends.getD 0 0)=true := by decide +kernel
def k43 : Nat→Bool := fun i=>fastK 43 i Data.p (Data.rows.getD 43 #[]) (Data.cols.getD 43 #[])
theorem ck430 : rangeCheck 0 3 k43=true := by decide +kernel
theorem ck433 : rangeCheck 3 3 k43=true := by decide +kernel
theorem ck436 : rangeCheck 6 3 k43=true := by decide +kernel
theorem ck439 : rangeCheck 9 3 k43=true := by decide +kernel
theorem ck4312 : rangeCheck 12 3 k43=true := by decide +kernel
theorem ck4315 : rangeCheck 15 3 k43=true := by decide +kernel
theorem ck4318 : rangeCheck 18 3 k43=true := by decide +kernel
theorem ck4321 : rangeCheck 21 3 k43=true := by decide +kernel
theorem ck4324 : rangeCheck 24 3 k43=true := by decide +kernel
theorem ck4327 : rangeCheck 27 3 k43=true := by decide +kernel
theorem ck4330 : rangeCheck 30 3 k43=true := by decide +kernel
theorem ck4333 : rangeCheck 33 3 k43=true := by decide +kernel
theorem ck4336 : rangeCheck 36 3 k43=true := by decide +kernel
theorem ck4339 : rangeCheck 39 3 k43=true := by decide +kernel
theorem ck4342 : rangeCheck 42 2 k43=true := by decide +kernel
theorem k43_ok : ∀i≤43,kernelOK 43 i Data.p (Data.rows.getD 43 #[]) (Data.cols.getD 43 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck430 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck433 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck436 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck439 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck4312 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck4315 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck4318 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck4321 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck4324 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck4327 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck4330 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck4333 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck4336 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck4339 (by omega) (by omega)
  exact checked_range ck4342 (by omega) (by omega)
theorem p44 : WeightOK 16 44 (Data.p.getD 44 0)=true := by decide +kernel
theorem a44 : WeightOK 4 44 (Data.a.getD 44 0)=true := by decide +kernel
theorem e44 : TermOK 44 (Data.ends.getD 0 0)=true := by decide +kernel
def k44 : Nat→Bool := fun i=>fastK 44 i Data.p (Data.rows.getD 44 #[]) (Data.cols.getD 44 #[])
theorem ck440 : rangeCheck 0 3 k44=true := by decide +kernel
theorem ck443 : rangeCheck 3 3 k44=true := by decide +kernel
theorem ck446 : rangeCheck 6 3 k44=true := by decide +kernel
theorem ck449 : rangeCheck 9 3 k44=true := by decide +kernel
theorem ck4412 : rangeCheck 12 3 k44=true := by decide +kernel
theorem ck4415 : rangeCheck 15 3 k44=true := by decide +kernel
theorem ck4418 : rangeCheck 18 3 k44=true := by decide +kernel
theorem ck4421 : rangeCheck 21 3 k44=true := by decide +kernel
theorem ck4424 : rangeCheck 24 3 k44=true := by decide +kernel
theorem ck4427 : rangeCheck 27 3 k44=true := by decide +kernel
theorem ck4430 : rangeCheck 30 3 k44=true := by decide +kernel
theorem ck4433 : rangeCheck 33 3 k44=true := by decide +kernel
theorem ck4436 : rangeCheck 36 3 k44=true := by decide +kernel
theorem ck4439 : rangeCheck 39 3 k44=true := by decide +kernel
theorem ck4442 : rangeCheck 42 3 k44=true := by decide +kernel
theorem k44_ok : ∀i≤44,kernelOK 44 i Data.p (Data.rows.getD 44 #[]) (Data.cols.getD 44 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck440 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck443 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck446 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck449 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck4412 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck4415 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck4418 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck4421 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck4424 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck4427 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck4430 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck4433 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck4436 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck4439 (by omega) (by omega)
  exact checked_range ck4442 (by omega) (by omega)
theorem p45 : WeightOK 16 45 (Data.p.getD 45 0)=true := by decide +kernel
theorem a45 : WeightOK 4 45 (Data.a.getD 45 0)=true := by decide +kernel
theorem e45 : TermOK 45 (Data.ends.getD 0 0)=true := by decide +kernel
def k45 : Nat→Bool := fun i=>fastK 45 i Data.p (Data.rows.getD 45 #[]) (Data.cols.getD 45 #[])
theorem ck450 : rangeCheck 0 3 k45=true := by decide +kernel
theorem ck453 : rangeCheck 3 3 k45=true := by decide +kernel
theorem ck456 : rangeCheck 6 3 k45=true := by decide +kernel
theorem ck459 : rangeCheck 9 3 k45=true := by decide +kernel
theorem ck4512 : rangeCheck 12 3 k45=true := by decide +kernel
theorem ck4515 : rangeCheck 15 3 k45=true := by decide +kernel
theorem ck4518 : rangeCheck 18 3 k45=true := by decide +kernel
theorem ck4521 : rangeCheck 21 3 k45=true := by decide +kernel
theorem ck4524 : rangeCheck 24 3 k45=true := by decide +kernel
theorem ck4527 : rangeCheck 27 3 k45=true := by decide +kernel
theorem ck4530 : rangeCheck 30 3 k45=true := by decide +kernel
theorem ck4533 : rangeCheck 33 3 k45=true := by decide +kernel
theorem ck4536 : rangeCheck 36 3 k45=true := by decide +kernel
theorem ck4539 : rangeCheck 39 3 k45=true := by decide +kernel
theorem ck4542 : rangeCheck 42 3 k45=true := by decide +kernel
theorem ck4545 : rangeCheck 45 1 k45=true := by decide +kernel
theorem k45_ok : ∀i≤45,kernelOK 45 i Data.p (Data.rows.getD 45 #[]) (Data.cols.getD 45 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck450 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck453 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck456 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck459 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck4512 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck4515 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck4518 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck4521 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck4524 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck4527 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck4530 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck4533 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck4536 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck4539 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck4542 (by omega) (by omega)
  exact checked_range ck4545 (by omega) (by omega)
theorem p46 : WeightOK 16 46 (Data.p.getD 46 0)=true := by decide +kernel
theorem a46 : WeightOK 4 46 (Data.a.getD 46 0)=true := by decide +kernel
theorem e46 : TermOK 46 (Data.ends.getD 0 0)=true := by decide +kernel
def k46 : Nat→Bool := fun i=>fastK 46 i Data.p (Data.rows.getD 46 #[]) (Data.cols.getD 46 #[])
theorem ck460 : rangeCheck 0 3 k46=true := by decide +kernel
theorem ck463 : rangeCheck 3 3 k46=true := by decide +kernel
theorem ck466 : rangeCheck 6 3 k46=true := by decide +kernel
theorem ck469 : rangeCheck 9 3 k46=true := by decide +kernel
theorem ck4612 : rangeCheck 12 3 k46=true := by decide +kernel
theorem ck4615 : rangeCheck 15 3 k46=true := by decide +kernel
theorem ck4618 : rangeCheck 18 3 k46=true := by decide +kernel
theorem ck4621 : rangeCheck 21 3 k46=true := by decide +kernel
theorem ck4624 : rangeCheck 24 3 k46=true := by decide +kernel
theorem ck4627 : rangeCheck 27 3 k46=true := by decide +kernel
theorem ck4630 : rangeCheck 30 3 k46=true := by decide +kernel
theorem ck4633 : rangeCheck 33 3 k46=true := by decide +kernel
theorem ck4636 : rangeCheck 36 3 k46=true := by decide +kernel
theorem ck4639 : rangeCheck 39 3 k46=true := by decide +kernel
theorem ck4642 : rangeCheck 42 3 k46=true := by decide +kernel
theorem ck4645 : rangeCheck 45 2 k46=true := by decide +kernel
theorem k46_ok : ∀i≤46,kernelOK 46 i Data.p (Data.rows.getD 46 #[]) (Data.cols.getD 46 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck460 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck463 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck466 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck469 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck4612 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck4615 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck4618 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck4621 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck4624 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck4627 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck4630 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck4633 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck4636 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck4639 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck4642 (by omega) (by omega)
  exact checked_range ck4645 (by omega) (by omega)
theorem p47 : WeightOK 16 47 (Data.p.getD 47 0)=true := by decide +kernel
theorem a47 : WeightOK 4 47 (Data.a.getD 47 0)=true := by decide +kernel
theorem e47 : TermOK 47 (Data.ends.getD 0 0)=true := by decide +kernel
def k47 : Nat→Bool := fun i=>fastK 47 i Data.p (Data.rows.getD 47 #[]) (Data.cols.getD 47 #[])
theorem ck470 : rangeCheck 0 3 k47=true := by decide +kernel
theorem ck473 : rangeCheck 3 3 k47=true := by decide +kernel
theorem ck476 : rangeCheck 6 3 k47=true := by decide +kernel
theorem ck479 : rangeCheck 9 3 k47=true := by decide +kernel
theorem ck4712 : rangeCheck 12 3 k47=true := by decide +kernel
theorem ck4715 : rangeCheck 15 3 k47=true := by decide +kernel
theorem ck4718 : rangeCheck 18 3 k47=true := by decide +kernel
theorem ck4721 : rangeCheck 21 3 k47=true := by decide +kernel
theorem ck4724 : rangeCheck 24 3 k47=true := by decide +kernel
theorem ck4727 : rangeCheck 27 3 k47=true := by decide +kernel
theorem ck4730 : rangeCheck 30 3 k47=true := by decide +kernel
theorem ck4733 : rangeCheck 33 3 k47=true := by decide +kernel
theorem ck4736 : rangeCheck 36 3 k47=true := by decide +kernel
theorem ck4739 : rangeCheck 39 3 k47=true := by decide +kernel
theorem ck4742 : rangeCheck 42 3 k47=true := by decide +kernel
theorem ck4745 : rangeCheck 45 3 k47=true := by decide +kernel
theorem k47_ok : ∀i≤47,kernelOK 47 i Data.p (Data.rows.getD 47 #[]) (Data.cols.getD 47 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck470 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck473 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck476 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck479 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck4712 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck4715 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck4718 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck4721 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck4724 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck4727 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck4730 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck4733 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck4736 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck4739 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck4742 (by omega) (by omega)
  exact checked_range ck4745 (by omega) (by omega)
theorem p48 : WeightOK 16 48 (Data.p.getD 48 0)=true := by decide +kernel
theorem a48 : WeightOK 4 48 (Data.a.getD 48 0)=true := by decide +kernel
theorem e48 : TermOK 48 (Data.ends.getD 0 0)=true := by decide +kernel
def k48 : Nat→Bool := fun i=>fastK 48 i Data.p (Data.rows.getD 48 #[]) (Data.cols.getD 48 #[])
theorem ck480 : rangeCheck 0 3 k48=true := by decide +kernel
theorem ck483 : rangeCheck 3 3 k48=true := by decide +kernel
theorem ck486 : rangeCheck 6 3 k48=true := by decide +kernel
theorem ck489 : rangeCheck 9 3 k48=true := by decide +kernel
theorem ck4812 : rangeCheck 12 3 k48=true := by decide +kernel
theorem ck4815 : rangeCheck 15 3 k48=true := by decide +kernel
theorem ck4818 : rangeCheck 18 3 k48=true := by decide +kernel
theorem ck4821 : rangeCheck 21 3 k48=true := by decide +kernel
theorem ck4824 : rangeCheck 24 3 k48=true := by decide +kernel
theorem ck4827 : rangeCheck 27 3 k48=true := by decide +kernel
theorem ck4830 : rangeCheck 30 3 k48=true := by decide +kernel
theorem ck4833 : rangeCheck 33 3 k48=true := by decide +kernel
theorem ck4836 : rangeCheck 36 3 k48=true := by decide +kernel
theorem ck4839 : rangeCheck 39 3 k48=true := by decide +kernel
theorem ck4842 : rangeCheck 42 3 k48=true := by decide +kernel
theorem ck4845 : rangeCheck 45 3 k48=true := by decide +kernel
theorem ck4848 : rangeCheck 48 1 k48=true := by decide +kernel
theorem k48_ok : ∀i≤48,kernelOK 48 i Data.p (Data.rows.getD 48 #[]) (Data.cols.getD 48 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck480 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck483 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck486 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck489 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck4812 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck4815 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck4818 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck4821 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck4824 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck4827 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck4830 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck4833 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck4836 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck4839 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck4842 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck4845 (by omega) (by omega)
  exact checked_range ck4848 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.G037_048
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.G037_048.k48_ok
