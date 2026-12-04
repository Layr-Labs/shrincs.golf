import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericEnds
import ShrincsGolfCandidate.Sparse2928.Proof.NumericQuickKernel
namespace ShrincsGolfCandidate.Sparse2928.Numeric.G049_060
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 1500000
theorem p49 : WeightOK 16 49 (Data.p.getD 49 0)=true := by decide +kernel
theorem a49 : WeightOK 4 49 (Data.a.getD 49 0)=true := by decide +kernel
theorem e49 : TermOK 49 (Data.ends.getD 0 0)=true := by decide +kernel
def k49 : Nat→Bool := fun i=>fastK 49 i Data.p (Data.rows.getD 49 #[]) (Data.cols.getD 49 #[])
theorem ck490 : rangeCheck 0 3 k49=true := by decide +kernel
theorem ck493 : rangeCheck 3 3 k49=true := by decide +kernel
theorem ck496 : rangeCheck 6 3 k49=true := by decide +kernel
theorem ck499 : rangeCheck 9 3 k49=true := by decide +kernel
theorem ck4912 : rangeCheck 12 3 k49=true := by decide +kernel
theorem ck4915 : rangeCheck 15 3 k49=true := by decide +kernel
theorem ck4918 : rangeCheck 18 3 k49=true := by decide +kernel
theorem ck4921 : rangeCheck 21 3 k49=true := by decide +kernel
theorem ck4924 : rangeCheck 24 3 k49=true := by decide +kernel
theorem ck4927 : rangeCheck 27 3 k49=true := by decide +kernel
theorem ck4930 : rangeCheck 30 3 k49=true := by decide +kernel
theorem ck4933 : rangeCheck 33 3 k49=true := by decide +kernel
theorem ck4936 : rangeCheck 36 3 k49=true := by decide +kernel
theorem ck4939 : rangeCheck 39 3 k49=true := by decide +kernel
theorem ck4942 : rangeCheck 42 3 k49=true := by decide +kernel
theorem ck4945 : rangeCheck 45 3 k49=true := by decide +kernel
theorem ck4948 : rangeCheck 48 2 k49=true := by decide +kernel
theorem k49_ok : ∀i≤49,kernelOK 49 i Data.p (Data.rows.getD 49 #[]) (Data.cols.getD 49 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck490 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck493 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck496 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck499 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck4912 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck4915 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck4918 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck4921 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck4924 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck4927 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck4930 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck4933 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck4936 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck4939 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck4942 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck4945 (by omega) (by omega)
  exact checked_range ck4948 (by omega) (by omega)
theorem p50 : WeightOK 16 50 (Data.p.getD 50 0)=true := by decide +kernel
theorem a50 : WeightOK 4 50 (Data.a.getD 50 0)=true := by decide +kernel
theorem e50 : TermOK 50 (Data.ends.getD 0 0)=true := by decide +kernel
def k50 : Nat→Bool := fun i=>fastK 50 i Data.p (Data.rows.getD 50 #[]) (Data.cols.getD 50 #[])
theorem ck500 : rangeCheck 0 3 k50=true := by decide +kernel
theorem ck503 : rangeCheck 3 3 k50=true := by decide +kernel
theorem ck506 : rangeCheck 6 3 k50=true := by decide +kernel
theorem ck509 : rangeCheck 9 3 k50=true := by decide +kernel
theorem ck5012 : rangeCheck 12 3 k50=true := by decide +kernel
theorem ck5015 : rangeCheck 15 3 k50=true := by decide +kernel
theorem ck5018 : rangeCheck 18 3 k50=true := by decide +kernel
theorem ck5021 : rangeCheck 21 3 k50=true := by decide +kernel
theorem ck5024 : rangeCheck 24 3 k50=true := by decide +kernel
theorem ck5027 : rangeCheck 27 3 k50=true := by decide +kernel
theorem ck5030 : rangeCheck 30 3 k50=true := by decide +kernel
theorem ck5033 : rangeCheck 33 3 k50=true := by decide +kernel
theorem ck5036 : rangeCheck 36 3 k50=true := by decide +kernel
theorem ck5039 : rangeCheck 39 3 k50=true := by decide +kernel
theorem ck5042 : rangeCheck 42 3 k50=true := by decide +kernel
theorem ck5045 : rangeCheck 45 3 k50=true := by decide +kernel
theorem ck5048 : rangeCheck 48 3 k50=true := by decide +kernel
theorem k50_ok : ∀i≤50,kernelOK 50 i Data.p (Data.rows.getD 50 #[]) (Data.cols.getD 50 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck500 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck503 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck506 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck509 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck5012 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck5015 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck5018 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck5021 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck5024 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck5027 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck5030 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck5033 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck5036 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck5039 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck5042 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck5045 (by omega) (by omega)
  exact checked_range ck5048 (by omega) (by omega)
theorem p51 : WeightOK 16 51 (Data.p.getD 51 0)=true := by decide +kernel
theorem a51 : WeightOK 4 51 (Data.a.getD 51 0)=true := by decide +kernel
theorem e51 : TermOK 51 (Data.ends.getD 0 0)=true := by decide +kernel
def k51 : Nat→Bool := fun i=>fastK 51 i Data.p (Data.rows.getD 51 #[]) (Data.cols.getD 51 #[])
theorem ck510 : rangeCheck 0 3 k51=true := by decide +kernel
theorem ck513 : rangeCheck 3 3 k51=true := by decide +kernel
theorem ck516 : rangeCheck 6 3 k51=true := by decide +kernel
theorem ck519 : rangeCheck 9 3 k51=true := by decide +kernel
theorem ck5112 : rangeCheck 12 3 k51=true := by decide +kernel
theorem ck5115 : rangeCheck 15 3 k51=true := by decide +kernel
theorem ck5118 : rangeCheck 18 3 k51=true := by decide +kernel
theorem ck5121 : rangeCheck 21 3 k51=true := by decide +kernel
theorem ck5124 : rangeCheck 24 3 k51=true := by decide +kernel
theorem ck5127 : rangeCheck 27 3 k51=true := by decide +kernel
theorem ck5130 : rangeCheck 30 3 k51=true := by decide +kernel
theorem ck5133 : rangeCheck 33 3 k51=true := by decide +kernel
theorem ck5136 : rangeCheck 36 3 k51=true := by decide +kernel
theorem ck5139 : rangeCheck 39 3 k51=true := by decide +kernel
theorem ck5142 : rangeCheck 42 3 k51=true := by decide +kernel
theorem ck5145 : rangeCheck 45 3 k51=true := by decide +kernel
theorem ck5148 : rangeCheck 48 3 k51=true := by decide +kernel
theorem ck5151 : rangeCheck 51 1 k51=true := by decide +kernel
theorem k51_ok : ∀i≤51,kernelOK 51 i Data.p (Data.rows.getD 51 #[]) (Data.cols.getD 51 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck510 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck513 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck516 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck519 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck5112 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck5115 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck5118 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck5121 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck5124 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck5127 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck5130 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck5133 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck5136 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck5139 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck5142 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck5145 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck5148 (by omega) (by omega)
  exact checked_range ck5151 (by omega) (by omega)
theorem p52 : WeightOK 16 52 (Data.p.getD 52 0)=true := by decide +kernel
theorem a52 : WeightOK 4 52 (Data.a.getD 52 0)=true := by decide +kernel
theorem e52 : TermOK 52 (Data.ends.getD 0 0)=true := by decide +kernel
def k52 : Nat→Bool := fun i=>fastK 52 i Data.p (Data.rows.getD 52 #[]) (Data.cols.getD 52 #[])
theorem ck520 : rangeCheck 0 3 k52=true := by decide +kernel
theorem ck523 : rangeCheck 3 3 k52=true := by decide +kernel
theorem ck526 : rangeCheck 6 3 k52=true := by decide +kernel
theorem ck529 : rangeCheck 9 3 k52=true := by decide +kernel
theorem ck5212 : rangeCheck 12 3 k52=true := by decide +kernel
theorem ck5215 : rangeCheck 15 3 k52=true := by decide +kernel
theorem ck5218 : rangeCheck 18 3 k52=true := by decide +kernel
theorem ck5221 : rangeCheck 21 3 k52=true := by decide +kernel
theorem ck5224 : rangeCheck 24 3 k52=true := by decide +kernel
theorem ck5227 : rangeCheck 27 3 k52=true := by decide +kernel
theorem ck5230 : rangeCheck 30 3 k52=true := by decide +kernel
theorem ck5233 : rangeCheck 33 3 k52=true := by decide +kernel
theorem ck5236 : rangeCheck 36 3 k52=true := by decide +kernel
theorem ck5239 : rangeCheck 39 3 k52=true := by decide +kernel
theorem ck5242 : rangeCheck 42 3 k52=true := by decide +kernel
theorem ck5245 : rangeCheck 45 3 k52=true := by decide +kernel
theorem ck5248 : rangeCheck 48 3 k52=true := by decide +kernel
theorem ck5251 : rangeCheck 51 2 k52=true := by decide +kernel
theorem k52_ok : ∀i≤52,kernelOK 52 i Data.p (Data.rows.getD 52 #[]) (Data.cols.getD 52 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck520 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck523 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck526 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck529 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck5212 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck5215 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck5218 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck5221 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck5224 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck5227 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck5230 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck5233 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck5236 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck5239 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck5242 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck5245 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck5248 (by omega) (by omega)
  exact checked_range ck5251 (by omega) (by omega)
theorem p53 : WeightOK 16 53 (Data.p.getD 53 0)=true := by decide +kernel
theorem a53 : WeightOK 4 53 (Data.a.getD 53 0)=true := by decide +kernel
theorem e53 : TermOK 53 (Data.ends.getD 0 0)=true := by decide +kernel
def k53 : Nat→Bool := fun i=>fastK 53 i Data.p (Data.rows.getD 53 #[]) (Data.cols.getD 53 #[])
theorem ck530 : rangeCheck 0 3 k53=true := by decide +kernel
theorem ck533 : rangeCheck 3 3 k53=true := by decide +kernel
theorem ck536 : rangeCheck 6 3 k53=true := by decide +kernel
theorem ck539 : rangeCheck 9 3 k53=true := by decide +kernel
theorem ck5312 : rangeCheck 12 3 k53=true := by decide +kernel
theorem ck5315 : rangeCheck 15 3 k53=true := by decide +kernel
theorem ck5318 : rangeCheck 18 3 k53=true := by decide +kernel
theorem ck5321 : rangeCheck 21 3 k53=true := by decide +kernel
theorem ck5324 : rangeCheck 24 3 k53=true := by decide +kernel
theorem ck5327 : rangeCheck 27 3 k53=true := by decide +kernel
theorem ck5330 : rangeCheck 30 3 k53=true := by decide +kernel
theorem ck5333 : rangeCheck 33 3 k53=true := by decide +kernel
theorem ck5336 : rangeCheck 36 3 k53=true := by decide +kernel
theorem ck5339 : rangeCheck 39 3 k53=true := by decide +kernel
theorem ck5342 : rangeCheck 42 3 k53=true := by decide +kernel
theorem ck5345 : rangeCheck 45 3 k53=true := by decide +kernel
theorem ck5348 : rangeCheck 48 3 k53=true := by decide +kernel
theorem ck5351 : rangeCheck 51 3 k53=true := by decide +kernel
theorem k53_ok : ∀i≤53,kernelOK 53 i Data.p (Data.rows.getD 53 #[]) (Data.cols.getD 53 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck530 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck533 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck536 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck539 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck5312 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck5315 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck5318 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck5321 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck5324 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck5327 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck5330 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck5333 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck5336 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck5339 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck5342 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck5345 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck5348 (by omega) (by omega)
  exact checked_range ck5351 (by omega) (by omega)
theorem p54 : WeightOK 16 54 (Data.p.getD 54 0)=true := by decide +kernel
theorem a54 : WeightOK 4 54 (Data.a.getD 54 0)=true := by decide +kernel
theorem e54 : TermOK 54 (Data.ends.getD 0 0)=true := by decide +kernel
def k54 : Nat→Bool := fun i=>fastK 54 i Data.p (Data.rows.getD 54 #[]) (Data.cols.getD 54 #[])
theorem ck540 : rangeCheck 0 3 k54=true := by decide +kernel
theorem ck543 : rangeCheck 3 3 k54=true := by decide +kernel
theorem ck546 : rangeCheck 6 3 k54=true := by decide +kernel
theorem ck549 : rangeCheck 9 3 k54=true := by decide +kernel
theorem ck5412 : rangeCheck 12 3 k54=true := by decide +kernel
theorem ck5415 : rangeCheck 15 3 k54=true := by decide +kernel
theorem ck5418 : rangeCheck 18 3 k54=true := by decide +kernel
theorem ck5421 : rangeCheck 21 3 k54=true := by decide +kernel
theorem ck5424 : rangeCheck 24 3 k54=true := by decide +kernel
theorem ck5427 : rangeCheck 27 3 k54=true := by decide +kernel
theorem ck5430 : rangeCheck 30 3 k54=true := by decide +kernel
theorem ck5433 : rangeCheck 33 3 k54=true := by decide +kernel
theorem ck5436 : rangeCheck 36 3 k54=true := by decide +kernel
theorem ck5439 : rangeCheck 39 3 k54=true := by decide +kernel
theorem ck5442 : rangeCheck 42 3 k54=true := by decide +kernel
theorem ck5445 : rangeCheck 45 3 k54=true := by decide +kernel
theorem ck5448 : rangeCheck 48 3 k54=true := by decide +kernel
theorem ck5451 : rangeCheck 51 3 k54=true := by decide +kernel
theorem ck5454 : rangeCheck 54 1 k54=true := by decide +kernel
theorem k54_ok : ∀i≤54,kernelOK 54 i Data.p (Data.rows.getD 54 #[]) (Data.cols.getD 54 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck540 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck543 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck546 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck549 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck5412 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck5415 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck5418 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck5421 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck5424 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck5427 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck5430 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck5433 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck5436 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck5439 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck5442 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck5445 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck5448 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck5451 (by omega) (by omega)
  exact checked_range ck5454 (by omega) (by omega)
theorem p55 : WeightOK 16 55 (Data.p.getD 55 0)=true := by decide +kernel
theorem a55 : WeightOK 4 55 (Data.a.getD 55 0)=true := by decide +kernel
theorem e55 : TermOK 55 (Data.ends.getD 0 0)=true := by decide +kernel
def k55 : Nat→Bool := fun i=>fastK 55 i Data.p (Data.rows.getD 55 #[]) (Data.cols.getD 55 #[])
theorem ck550 : rangeCheck 0 3 k55=true := by decide +kernel
theorem ck553 : rangeCheck 3 3 k55=true := by decide +kernel
theorem ck556 : rangeCheck 6 3 k55=true := by decide +kernel
theorem ck559 : rangeCheck 9 3 k55=true := by decide +kernel
theorem ck5512 : rangeCheck 12 3 k55=true := by decide +kernel
theorem ck5515 : rangeCheck 15 3 k55=true := by decide +kernel
theorem ck5518 : rangeCheck 18 3 k55=true := by decide +kernel
theorem ck5521 : rangeCheck 21 3 k55=true := by decide +kernel
theorem ck5524 : rangeCheck 24 3 k55=true := by decide +kernel
theorem ck5527 : rangeCheck 27 3 k55=true := by decide +kernel
theorem ck5530 : rangeCheck 30 3 k55=true := by decide +kernel
theorem ck5533 : rangeCheck 33 3 k55=true := by decide +kernel
theorem ck5536 : rangeCheck 36 3 k55=true := by decide +kernel
theorem ck5539 : rangeCheck 39 3 k55=true := by decide +kernel
theorem ck5542 : rangeCheck 42 3 k55=true := by decide +kernel
theorem ck5545 : rangeCheck 45 3 k55=true := by decide +kernel
theorem ck5548 : rangeCheck 48 3 k55=true := by decide +kernel
theorem ck5551 : rangeCheck 51 3 k55=true := by decide +kernel
theorem ck5554 : rangeCheck 54 2 k55=true := by decide +kernel
theorem k55_ok : ∀i≤55,kernelOK 55 i Data.p (Data.rows.getD 55 #[]) (Data.cols.getD 55 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck550 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck553 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck556 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck559 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck5512 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck5515 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck5518 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck5521 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck5524 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck5527 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck5530 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck5533 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck5536 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck5539 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck5542 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck5545 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck5548 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck5551 (by omega) (by omega)
  exact checked_range ck5554 (by omega) (by omega)
theorem p56 : WeightOK 16 56 (Data.p.getD 56 0)=true := by decide +kernel
theorem a56 : WeightOK 4 56 (Data.a.getD 56 0)=true := by decide +kernel
theorem e56 : TermOK 56 (Data.ends.getD 0 0)=true := by decide +kernel
def k56 : Nat→Bool := fun i=>fastK 56 i Data.p (Data.rows.getD 56 #[]) (Data.cols.getD 56 #[])
theorem ck560 : rangeCheck 0 3 k56=true := by decide +kernel
theorem ck563 : rangeCheck 3 3 k56=true := by decide +kernel
theorem ck566 : rangeCheck 6 3 k56=true := by decide +kernel
theorem ck569 : rangeCheck 9 3 k56=true := by decide +kernel
theorem ck5612 : rangeCheck 12 3 k56=true := by decide +kernel
theorem ck5615 : rangeCheck 15 3 k56=true := by decide +kernel
theorem ck5618 : rangeCheck 18 3 k56=true := by decide +kernel
theorem ck5621 : rangeCheck 21 3 k56=true := by decide +kernel
theorem ck5624 : rangeCheck 24 3 k56=true := by decide +kernel
theorem ck5627 : rangeCheck 27 3 k56=true := by decide +kernel
theorem ck5630 : rangeCheck 30 3 k56=true := by decide +kernel
theorem ck5633 : rangeCheck 33 3 k56=true := by decide +kernel
theorem ck5636 : rangeCheck 36 3 k56=true := by decide +kernel
theorem ck5639 : rangeCheck 39 3 k56=true := by decide +kernel
theorem ck5642 : rangeCheck 42 3 k56=true := by decide +kernel
theorem ck5645 : rangeCheck 45 3 k56=true := by decide +kernel
theorem ck5648 : rangeCheck 48 3 k56=true := by decide +kernel
theorem ck5651 : rangeCheck 51 3 k56=true := by decide +kernel
theorem ck5654 : rangeCheck 54 3 k56=true := by decide +kernel
theorem k56_ok : ∀i≤56,kernelOK 56 i Data.p (Data.rows.getD 56 #[]) (Data.cols.getD 56 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck560 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck563 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck566 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck569 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck5612 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck5615 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck5618 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck5621 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck5624 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck5627 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck5630 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck5633 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck5636 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck5639 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck5642 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck5645 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck5648 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck5651 (by omega) (by omega)
  exact checked_range ck5654 (by omega) (by omega)
theorem p57 : WeightOK 16 57 (Data.p.getD 57 0)=true := by decide +kernel
theorem a57 : WeightOK 4 57 (Data.a.getD 57 0)=true := by decide +kernel
theorem e57 : TermOK 57 (Data.ends.getD 0 0)=true := by decide +kernel
def k57 : Nat→Bool := fun i=>fastK 57 i Data.p (Data.rows.getD 57 #[]) (Data.cols.getD 57 #[])
theorem ck570 : rangeCheck 0 3 k57=true := by decide +kernel
theorem ck573 : rangeCheck 3 3 k57=true := by decide +kernel
theorem ck576 : rangeCheck 6 3 k57=true := by decide +kernel
theorem ck579 : rangeCheck 9 3 k57=true := by decide +kernel
theorem ck5712 : rangeCheck 12 3 k57=true := by decide +kernel
theorem ck5715 : rangeCheck 15 3 k57=true := by decide +kernel
theorem ck5718 : rangeCheck 18 3 k57=true := by decide +kernel
theorem ck5721 : rangeCheck 21 3 k57=true := by decide +kernel
theorem ck5724 : rangeCheck 24 3 k57=true := by decide +kernel
theorem ck5727 : rangeCheck 27 3 k57=true := by decide +kernel
theorem ck5730 : rangeCheck 30 3 k57=true := by decide +kernel
theorem ck5733 : rangeCheck 33 3 k57=true := by decide +kernel
theorem ck5736 : rangeCheck 36 3 k57=true := by decide +kernel
theorem ck5739 : rangeCheck 39 3 k57=true := by decide +kernel
theorem ck5742 : rangeCheck 42 3 k57=true := by decide +kernel
theorem ck5745 : rangeCheck 45 3 k57=true := by decide +kernel
theorem ck5748 : rangeCheck 48 3 k57=true := by decide +kernel
theorem ck5751 : rangeCheck 51 3 k57=true := by decide +kernel
theorem ck5754 : rangeCheck 54 3 k57=true := by decide +kernel
theorem ck5757 : rangeCheck 57 1 k57=true := by decide +kernel
theorem k57_ok : ∀i≤57,kernelOK 57 i Data.p (Data.rows.getD 57 #[]) (Data.cols.getD 57 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck570 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck573 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck576 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck579 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck5712 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck5715 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck5718 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck5721 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck5724 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck5727 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck5730 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck5733 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck5736 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck5739 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck5742 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck5745 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck5748 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck5751 (by omega) (by omega)
  by_cases h54 : i<57
  · exact checked_range ck5754 (by omega) (by omega)
  exact checked_range ck5757 (by omega) (by omega)
theorem p58 : WeightOK 16 58 (Data.p.getD 58 0)=true := by decide +kernel
theorem a58 : WeightOK 4 58 (Data.a.getD 58 0)=true := by decide +kernel
theorem e58 : TermOK 58 (Data.ends.getD 0 0)=true := by decide +kernel
def k58 : Nat→Bool := fun i=>fastK 58 i Data.p (Data.rows.getD 58 #[]) (Data.cols.getD 58 #[])
theorem ck580 : rangeCheck 0 3 k58=true := by decide +kernel
theorem ck583 : rangeCheck 3 3 k58=true := by decide +kernel
theorem ck586 : rangeCheck 6 3 k58=true := by decide +kernel
theorem ck589 : rangeCheck 9 3 k58=true := by decide +kernel
theorem ck5812 : rangeCheck 12 3 k58=true := by decide +kernel
theorem ck5815 : rangeCheck 15 3 k58=true := by decide +kernel
theorem ck5818 : rangeCheck 18 3 k58=true := by decide +kernel
theorem ck5821 : rangeCheck 21 3 k58=true := by decide +kernel
theorem ck5824 : rangeCheck 24 3 k58=true := by decide +kernel
theorem ck5827 : rangeCheck 27 3 k58=true := by decide +kernel
theorem ck5830 : rangeCheck 30 3 k58=true := by decide +kernel
theorem ck5833 : rangeCheck 33 3 k58=true := by decide +kernel
theorem ck5836 : rangeCheck 36 3 k58=true := by decide +kernel
theorem ck5839 : rangeCheck 39 3 k58=true := by decide +kernel
theorem ck5842 : rangeCheck 42 3 k58=true := by decide +kernel
theorem ck5845 : rangeCheck 45 3 k58=true := by decide +kernel
theorem ck5848 : rangeCheck 48 3 k58=true := by decide +kernel
theorem ck5851 : rangeCheck 51 3 k58=true := by decide +kernel
theorem ck5854 : rangeCheck 54 3 k58=true := by decide +kernel
theorem ck5857 : rangeCheck 57 2 k58=true := by decide +kernel
theorem k58_ok : ∀i≤58,kernelOK 58 i Data.p (Data.rows.getD 58 #[]) (Data.cols.getD 58 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck580 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck583 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck586 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck589 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck5812 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck5815 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck5818 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck5821 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck5824 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck5827 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck5830 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck5833 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck5836 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck5839 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck5842 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck5845 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck5848 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck5851 (by omega) (by omega)
  by_cases h54 : i<57
  · exact checked_range ck5854 (by omega) (by omega)
  exact checked_range ck5857 (by omega) (by omega)
theorem p59 : WeightOK 16 59 (Data.p.getD 59 0)=true := by decide +kernel
theorem a59 : WeightOK 4 59 (Data.a.getD 59 0)=true := by decide +kernel
theorem e59 : TermOK 59 (Data.ends.getD 0 0)=true := by decide +kernel
def k59 : Nat→Bool := fun i=>fastK 59 i Data.p (Data.rows.getD 59 #[]) (Data.cols.getD 59 #[])
theorem ck590 : rangeCheck 0 3 k59=true := by decide +kernel
theorem ck593 : rangeCheck 3 3 k59=true := by decide +kernel
theorem ck596 : rangeCheck 6 3 k59=true := by decide +kernel
theorem ck599 : rangeCheck 9 3 k59=true := by decide +kernel
theorem ck5912 : rangeCheck 12 3 k59=true := by decide +kernel
theorem ck5915 : rangeCheck 15 3 k59=true := by decide +kernel
theorem ck5918 : rangeCheck 18 3 k59=true := by decide +kernel
theorem ck5921 : rangeCheck 21 3 k59=true := by decide +kernel
theorem ck5924 : rangeCheck 24 3 k59=true := by decide +kernel
theorem ck5927 : rangeCheck 27 3 k59=true := by decide +kernel
theorem ck5930 : rangeCheck 30 3 k59=true := by decide +kernel
theorem ck5933 : rangeCheck 33 3 k59=true := by decide +kernel
theorem ck5936 : rangeCheck 36 3 k59=true := by decide +kernel
theorem ck5939 : rangeCheck 39 3 k59=true := by decide +kernel
theorem ck5942 : rangeCheck 42 3 k59=true := by decide +kernel
theorem ck5945 : rangeCheck 45 3 k59=true := by decide +kernel
theorem ck5948 : rangeCheck 48 3 k59=true := by decide +kernel
theorem ck5951 : rangeCheck 51 3 k59=true := by decide +kernel
theorem ck5954 : rangeCheck 54 3 k59=true := by decide +kernel
theorem ck5957 : rangeCheck 57 3 k59=true := by decide +kernel
theorem k59_ok : ∀i≤59,kernelOK 59 i Data.p (Data.rows.getD 59 #[]) (Data.cols.getD 59 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck590 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck593 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck596 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck599 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck5912 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck5915 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck5918 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck5921 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck5924 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck5927 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck5930 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck5933 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck5936 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck5939 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck5942 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck5945 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck5948 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck5951 (by omega) (by omega)
  by_cases h54 : i<57
  · exact checked_range ck5954 (by omega) (by omega)
  exact checked_range ck5957 (by omega) (by omega)
theorem p60 : WeightOK 16 60 (Data.p.getD 60 0)=true := by decide +kernel
theorem a60 : WeightOK 4 60 (Data.a.getD 60 0)=true := by decide +kernel
theorem e60 : TermOK 60 (Data.ends.getD 0 0)=true := by decide +kernel
def k60 : Nat→Bool := fun i=>fastK 60 i Data.p (Data.rows.getD 60 #[]) (Data.cols.getD 60 #[])
theorem ck600 : rangeCheck 0 3 k60=true := by decide +kernel
theorem ck603 : rangeCheck 3 3 k60=true := by decide +kernel
theorem ck606 : rangeCheck 6 3 k60=true := by decide +kernel
theorem ck609 : rangeCheck 9 3 k60=true := by decide +kernel
theorem ck6012 : rangeCheck 12 3 k60=true := by decide +kernel
theorem ck6015 : rangeCheck 15 3 k60=true := by decide +kernel
theorem ck6018 : rangeCheck 18 3 k60=true := by decide +kernel
theorem ck6021 : rangeCheck 21 3 k60=true := by decide +kernel
theorem ck6024 : rangeCheck 24 3 k60=true := by decide +kernel
theorem ck6027 : rangeCheck 27 3 k60=true := by decide +kernel
theorem ck6030 : rangeCheck 30 3 k60=true := by decide +kernel
theorem ck6033 : rangeCheck 33 3 k60=true := by decide +kernel
theorem ck6036 : rangeCheck 36 3 k60=true := by decide +kernel
theorem ck6039 : rangeCheck 39 3 k60=true := by decide +kernel
theorem ck6042 : rangeCheck 42 3 k60=true := by decide +kernel
theorem ck6045 : rangeCheck 45 3 k60=true := by decide +kernel
theorem ck6048 : rangeCheck 48 3 k60=true := by decide +kernel
theorem ck6051 : rangeCheck 51 3 k60=true := by decide +kernel
theorem ck6054 : rangeCheck 54 3 k60=true := by decide +kernel
theorem ck6057 : rangeCheck 57 3 k60=true := by decide +kernel
theorem ck6060 : rangeCheck 60 1 k60=true := by decide +kernel
theorem k60_ok : ∀i≤60,kernelOK 60 i Data.p (Data.rows.getD 60 #[]) (Data.cols.getD 60 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck600 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck603 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck606 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck609 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck6012 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck6015 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck6018 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck6021 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck6024 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck6027 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck6030 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck6033 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck6036 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck6039 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck6042 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck6045 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck6048 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck6051 (by omega) (by omega)
  by_cases h54 : i<57
  · exact checked_range ck6054 (by omega) (by omega)
  by_cases h57 : i<60
  · exact checked_range ck6057 (by omega) (by omega)
  exact checked_range ck6060 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.G049_060
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.G049_060.k60_ok
