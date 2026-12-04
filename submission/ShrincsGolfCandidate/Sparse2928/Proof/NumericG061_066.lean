import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobals
import ShrincsGolfCandidate.Sparse2928.Proof.NumericEnds
import ShrincsGolfCandidate.Sparse2928.Proof.NumericQuickKernel
namespace ShrincsGolfCandidate.Sparse2928.Numeric.G061_066
open Lane
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 1500000
theorem p61 : WeightOK 16 61 (Data.p.getD 61 0)=true := by decide +kernel
theorem a61 : WeightOK 4 61 (Data.a.getD 61 0)=true := by decide +kernel
theorem e61 : TermOK 61 (Data.ends.getD 0 0)=true := by decide +kernel
def k61 : Nat→Bool := fun i=>fastK 61 i Data.p (Data.rows.getD 61 #[]) (Data.cols.getD 61 #[])
theorem ck610 : rangeCheck 0 3 k61=true := by decide +kernel
theorem ck613 : rangeCheck 3 3 k61=true := by decide +kernel
theorem ck616 : rangeCheck 6 3 k61=true := by decide +kernel
theorem ck619 : rangeCheck 9 3 k61=true := by decide +kernel
theorem ck6112 : rangeCheck 12 3 k61=true := by decide +kernel
theorem ck6115 : rangeCheck 15 3 k61=true := by decide +kernel
theorem ck6118 : rangeCheck 18 3 k61=true := by decide +kernel
theorem ck6121 : rangeCheck 21 3 k61=true := by decide +kernel
theorem ck6124 : rangeCheck 24 3 k61=true := by decide +kernel
theorem ck6127 : rangeCheck 27 3 k61=true := by decide +kernel
theorem ck6130 : rangeCheck 30 3 k61=true := by decide +kernel
theorem ck6133 : rangeCheck 33 3 k61=true := by decide +kernel
theorem ck6136 : rangeCheck 36 3 k61=true := by decide +kernel
theorem ck6139 : rangeCheck 39 3 k61=true := by decide +kernel
theorem ck6142 : rangeCheck 42 3 k61=true := by decide +kernel
theorem ck6145 : rangeCheck 45 3 k61=true := by decide +kernel
theorem ck6148 : rangeCheck 48 3 k61=true := by decide +kernel
theorem ck6151 : rangeCheck 51 3 k61=true := by decide +kernel
theorem ck6154 : rangeCheck 54 3 k61=true := by decide +kernel
theorem ck6157 : rangeCheck 57 3 k61=true := by decide +kernel
theorem ck6160 : rangeCheck 60 2 k61=true := by decide +kernel
theorem k61_ok : ∀i≤61,kernelOK 61 i Data.p (Data.rows.getD 61 #[]) (Data.cols.getD 61 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck610 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck613 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck616 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck619 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck6112 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck6115 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck6118 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck6121 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck6124 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck6127 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck6130 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck6133 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck6136 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck6139 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck6142 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck6145 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck6148 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck6151 (by omega) (by omega)
  by_cases h54 : i<57
  · exact checked_range ck6154 (by omega) (by omega)
  by_cases h57 : i<60
  · exact checked_range ck6157 (by omega) (by omega)
  exact checked_range ck6160 (by omega) (by omega)
theorem p62 : WeightOK 16 62 (Data.p.getD 62 0)=true := by decide +kernel
theorem a62 : WeightOK 4 62 (Data.a.getD 62 0)=true := by decide +kernel
theorem e62 : TermOK 62 (Data.ends.getD 0 0)=true := by decide +kernel
def k62 : Nat→Bool := fun i=>fastK 62 i Data.p (Data.rows.getD 62 #[]) (Data.cols.getD 62 #[])
theorem ck620 : rangeCheck 0 3 k62=true := by decide +kernel
theorem ck623 : rangeCheck 3 3 k62=true := by decide +kernel
theorem ck626 : rangeCheck 6 3 k62=true := by decide +kernel
theorem ck629 : rangeCheck 9 3 k62=true := by decide +kernel
theorem ck6212 : rangeCheck 12 3 k62=true := by decide +kernel
theorem ck6215 : rangeCheck 15 3 k62=true := by decide +kernel
theorem ck6218 : rangeCheck 18 3 k62=true := by decide +kernel
theorem ck6221 : rangeCheck 21 3 k62=true := by decide +kernel
theorem ck6224 : rangeCheck 24 3 k62=true := by decide +kernel
theorem ck6227 : rangeCheck 27 3 k62=true := by decide +kernel
theorem ck6230 : rangeCheck 30 3 k62=true := by decide +kernel
theorem ck6233 : rangeCheck 33 3 k62=true := by decide +kernel
theorem ck6236 : rangeCheck 36 3 k62=true := by decide +kernel
theorem ck6239 : rangeCheck 39 3 k62=true := by decide +kernel
theorem ck6242 : rangeCheck 42 3 k62=true := by decide +kernel
theorem ck6245 : rangeCheck 45 3 k62=true := by decide +kernel
theorem ck6248 : rangeCheck 48 3 k62=true := by decide +kernel
theorem ck6251 : rangeCheck 51 3 k62=true := by decide +kernel
theorem ck6254 : rangeCheck 54 3 k62=true := by decide +kernel
theorem ck6257 : rangeCheck 57 3 k62=true := by decide +kernel
theorem ck6260 : rangeCheck 60 3 k62=true := by decide +kernel
theorem k62_ok : ∀i≤62,kernelOK 62 i Data.p (Data.rows.getD 62 #[]) (Data.cols.getD 62 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck620 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck623 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck626 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck629 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck6212 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck6215 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck6218 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck6221 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck6224 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck6227 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck6230 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck6233 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck6236 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck6239 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck6242 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck6245 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck6248 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck6251 (by omega) (by omega)
  by_cases h54 : i<57
  · exact checked_range ck6254 (by omega) (by omega)
  by_cases h57 : i<60
  · exact checked_range ck6257 (by omega) (by omega)
  exact checked_range ck6260 (by omega) (by omega)
theorem p63 : WeightOK 16 63 (Data.p.getD 63 0)=true := by decide +kernel
theorem a63 : WeightOK 4 63 (Data.a.getD 63 0)=true := by decide +kernel
theorem e63 : TermOK 63 (Data.ends.getD 0 0)=true := by decide +kernel
def k63 : Nat→Bool := fun i=>fastK 63 i Data.p (Data.rows.getD 63 #[]) (Data.cols.getD 63 #[])
theorem ck630 : rangeCheck 0 3 k63=true := by decide +kernel
theorem ck633 : rangeCheck 3 3 k63=true := by decide +kernel
theorem ck636 : rangeCheck 6 3 k63=true := by decide +kernel
theorem ck639 : rangeCheck 9 3 k63=true := by decide +kernel
theorem ck6312 : rangeCheck 12 3 k63=true := by decide +kernel
theorem ck6315 : rangeCheck 15 3 k63=true := by decide +kernel
theorem ck6318 : rangeCheck 18 3 k63=true := by decide +kernel
theorem ck6321 : rangeCheck 21 3 k63=true := by decide +kernel
theorem ck6324 : rangeCheck 24 3 k63=true := by decide +kernel
theorem ck6327 : rangeCheck 27 3 k63=true := by decide +kernel
theorem ck6330 : rangeCheck 30 3 k63=true := by decide +kernel
theorem ck6333 : rangeCheck 33 3 k63=true := by decide +kernel
theorem ck6336 : rangeCheck 36 3 k63=true := by decide +kernel
theorem ck6339 : rangeCheck 39 3 k63=true := by decide +kernel
theorem ck6342 : rangeCheck 42 3 k63=true := by decide +kernel
theorem ck6345 : rangeCheck 45 3 k63=true := by decide +kernel
theorem ck6348 : rangeCheck 48 3 k63=true := by decide +kernel
theorem ck6351 : rangeCheck 51 3 k63=true := by decide +kernel
theorem ck6354 : rangeCheck 54 3 k63=true := by decide +kernel
theorem ck6357 : rangeCheck 57 3 k63=true := by decide +kernel
theorem ck6360 : rangeCheck 60 3 k63=true := by decide +kernel
theorem ck6363 : rangeCheck 63 1 k63=true := by decide +kernel
theorem k63_ok : ∀i≤63,kernelOK 63 i Data.p (Data.rows.getD 63 #[]) (Data.cols.getD 63 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck630 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck633 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck636 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck639 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck6312 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck6315 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck6318 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck6321 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck6324 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck6327 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck6330 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck6333 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck6336 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck6339 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck6342 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck6345 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck6348 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck6351 (by omega) (by omega)
  by_cases h54 : i<57
  · exact checked_range ck6354 (by omega) (by omega)
  by_cases h57 : i<60
  · exact checked_range ck6357 (by omega) (by omega)
  by_cases h60 : i<63
  · exact checked_range ck6360 (by omega) (by omega)
  exact checked_range ck6363 (by omega) (by omega)
theorem p64 : WeightOK 16 64 (Data.p.getD 64 0)=true := by decide +kernel
theorem a64 : WeightOK 4 64 (Data.a.getD 64 0)=true := by decide +kernel
theorem e64 : TermOK 64 (Data.ends.getD 0 0)=true := by decide +kernel
def k64 : Nat→Bool := fun i=>fastK 64 i Data.p (Data.rows.getD 64 #[]) (Data.cols.getD 64 #[])
theorem ck640 : rangeCheck 0 3 k64=true := by decide +kernel
theorem ck643 : rangeCheck 3 3 k64=true := by decide +kernel
theorem ck646 : rangeCheck 6 3 k64=true := by decide +kernel
theorem ck649 : rangeCheck 9 3 k64=true := by decide +kernel
theorem ck6412 : rangeCheck 12 3 k64=true := by decide +kernel
theorem ck6415 : rangeCheck 15 3 k64=true := by decide +kernel
theorem ck6418 : rangeCheck 18 3 k64=true := by decide +kernel
theorem ck6421 : rangeCheck 21 3 k64=true := by decide +kernel
theorem ck6424 : rangeCheck 24 3 k64=true := by decide +kernel
theorem ck6427 : rangeCheck 27 3 k64=true := by decide +kernel
theorem ck6430 : rangeCheck 30 3 k64=true := by decide +kernel
theorem ck6433 : rangeCheck 33 3 k64=true := by decide +kernel
theorem ck6436 : rangeCheck 36 3 k64=true := by decide +kernel
theorem ck6439 : rangeCheck 39 3 k64=true := by decide +kernel
theorem ck6442 : rangeCheck 42 3 k64=true := by decide +kernel
theorem ck6445 : rangeCheck 45 3 k64=true := by decide +kernel
theorem ck6448 : rangeCheck 48 3 k64=true := by decide +kernel
theorem ck6451 : rangeCheck 51 3 k64=true := by decide +kernel
theorem ck6454 : rangeCheck 54 3 k64=true := by decide +kernel
theorem ck6457 : rangeCheck 57 3 k64=true := by decide +kernel
theorem ck6460 : rangeCheck 60 3 k64=true := by decide +kernel
theorem ck6463 : rangeCheck 63 2 k64=true := by decide +kernel
theorem k64_ok : ∀i≤64,kernelOK 64 i Data.p (Data.rows.getD 64 #[]) (Data.cols.getD 64 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck640 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck643 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck646 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck649 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck6412 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck6415 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck6418 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck6421 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck6424 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck6427 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck6430 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck6433 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck6436 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck6439 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck6442 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck6445 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck6448 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck6451 (by omega) (by omega)
  by_cases h54 : i<57
  · exact checked_range ck6454 (by omega) (by omega)
  by_cases h57 : i<60
  · exact checked_range ck6457 (by omega) (by omega)
  by_cases h60 : i<63
  · exact checked_range ck6460 (by omega) (by omega)
  exact checked_range ck6463 (by omega) (by omega)
theorem p65 : WeightOK 16 65 (Data.p.getD 65 0)=true := by decide +kernel
theorem a65 : WeightOK 4 65 (Data.a.getD 65 0)=true := by decide +kernel
theorem e65 : TermOK 65 (Data.ends.getD 0 0)=true := by decide +kernel
def k65 : Nat→Bool := fun i=>fastK 65 i Data.p (Data.rows.getD 65 #[]) (Data.cols.getD 65 #[])
theorem ck650 : rangeCheck 0 3 k65=true := by decide +kernel
theorem ck653 : rangeCheck 3 3 k65=true := by decide +kernel
theorem ck656 : rangeCheck 6 3 k65=true := by decide +kernel
theorem ck659 : rangeCheck 9 3 k65=true := by decide +kernel
theorem ck6512 : rangeCheck 12 3 k65=true := by decide +kernel
theorem ck6515 : rangeCheck 15 3 k65=true := by decide +kernel
theorem ck6518 : rangeCheck 18 3 k65=true := by decide +kernel
theorem ck6521 : rangeCheck 21 3 k65=true := by decide +kernel
theorem ck6524 : rangeCheck 24 3 k65=true := by decide +kernel
theorem ck6527 : rangeCheck 27 3 k65=true := by decide +kernel
theorem ck6530 : rangeCheck 30 3 k65=true := by decide +kernel
theorem ck6533 : rangeCheck 33 3 k65=true := by decide +kernel
theorem ck6536 : rangeCheck 36 3 k65=true := by decide +kernel
theorem ck6539 : rangeCheck 39 3 k65=true := by decide +kernel
theorem ck6542 : rangeCheck 42 3 k65=true := by decide +kernel
theorem ck6545 : rangeCheck 45 3 k65=true := by decide +kernel
theorem ck6548 : rangeCheck 48 3 k65=true := by decide +kernel
theorem ck6551 : rangeCheck 51 3 k65=true := by decide +kernel
theorem ck6554 : rangeCheck 54 3 k65=true := by decide +kernel
theorem ck6557 : rangeCheck 57 3 k65=true := by decide +kernel
theorem ck6560 : rangeCheck 60 3 k65=true := by decide +kernel
theorem ck6563 : rangeCheck 63 3 k65=true := by decide +kernel
theorem k65_ok : ∀i≤65,kernelOK 65 i Data.p (Data.rows.getD 65 #[]) (Data.cols.getD 65 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck650 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck653 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck656 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck659 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck6512 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck6515 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck6518 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck6521 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck6524 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck6527 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck6530 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck6533 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck6536 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck6539 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck6542 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck6545 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck6548 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck6551 (by omega) (by omega)
  by_cases h54 : i<57
  · exact checked_range ck6554 (by omega) (by omega)
  by_cases h57 : i<60
  · exact checked_range ck6557 (by omega) (by omega)
  by_cases h60 : i<63
  · exact checked_range ck6560 (by omega) (by omega)
  exact checked_range ck6563 (by omega) (by omega)
theorem p66 : WeightOK 16 66 (Data.p.getD 66 0)=true := by decide +kernel
theorem a66 : WeightOK 4 66 (Data.a.getD 66 0)=true := by decide +kernel
theorem e66 : TermOK 66 (Data.ends.getD 0 0)=true := by decide +kernel
def k66 : Nat→Bool := fun i=>fastK 66 i Data.p (Data.rows.getD 66 #[]) (Data.cols.getD 66 #[])
theorem ck660 : rangeCheck 0 3 k66=true := by decide +kernel
theorem ck663 : rangeCheck 3 3 k66=true := by decide +kernel
theorem ck666 : rangeCheck 6 3 k66=true := by decide +kernel
theorem ck669 : rangeCheck 9 3 k66=true := by decide +kernel
theorem ck6612 : rangeCheck 12 3 k66=true := by decide +kernel
theorem ck6615 : rangeCheck 15 3 k66=true := by decide +kernel
theorem ck6618 : rangeCheck 18 3 k66=true := by decide +kernel
theorem ck6621 : rangeCheck 21 3 k66=true := by decide +kernel
theorem ck6624 : rangeCheck 24 3 k66=true := by decide +kernel
theorem ck6627 : rangeCheck 27 3 k66=true := by decide +kernel
theorem ck6630 : rangeCheck 30 3 k66=true := by decide +kernel
theorem ck6633 : rangeCheck 33 3 k66=true := by decide +kernel
theorem ck6636 : rangeCheck 36 3 k66=true := by decide +kernel
theorem ck6639 : rangeCheck 39 3 k66=true := by decide +kernel
theorem ck6642 : rangeCheck 42 3 k66=true := by decide +kernel
theorem ck6645 : rangeCheck 45 3 k66=true := by decide +kernel
theorem ck6648 : rangeCheck 48 3 k66=true := by decide +kernel
theorem ck6651 : rangeCheck 51 3 k66=true := by decide +kernel
theorem ck6654 : rangeCheck 54 3 k66=true := by decide +kernel
theorem ck6657 : rangeCheck 57 3 k66=true := by decide +kernel
theorem ck6660 : rangeCheck 60 3 k66=true := by decide +kernel
theorem ck6663 : rangeCheck 63 3 k66=true := by decide +kernel
theorem ck6666 : rangeCheck 66 1 k66=true := by decide +kernel
theorem k66_ok : ∀i≤66,kernelOK 66 i Data.p (Data.rows.getD 66 #[]) (Data.cols.getD 66 #[])=true := by
  intro i hi
  rw [kernel_fast]
  by_cases h0 : i<3
  · exact checked_range ck660 (by omega) (by omega)
  by_cases h3 : i<6
  · exact checked_range ck663 (by omega) (by omega)
  by_cases h6 : i<9
  · exact checked_range ck666 (by omega) (by omega)
  by_cases h9 : i<12
  · exact checked_range ck669 (by omega) (by omega)
  by_cases h12 : i<15
  · exact checked_range ck6612 (by omega) (by omega)
  by_cases h15 : i<18
  · exact checked_range ck6615 (by omega) (by omega)
  by_cases h18 : i<21
  · exact checked_range ck6618 (by omega) (by omega)
  by_cases h21 : i<24
  · exact checked_range ck6621 (by omega) (by omega)
  by_cases h24 : i<27
  · exact checked_range ck6624 (by omega) (by omega)
  by_cases h27 : i<30
  · exact checked_range ck6627 (by omega) (by omega)
  by_cases h30 : i<33
  · exact checked_range ck6630 (by omega) (by omega)
  by_cases h33 : i<36
  · exact checked_range ck6633 (by omega) (by omega)
  by_cases h36 : i<39
  · exact checked_range ck6636 (by omega) (by omega)
  by_cases h39 : i<42
  · exact checked_range ck6639 (by omega) (by omega)
  by_cases h42 : i<45
  · exact checked_range ck6642 (by omega) (by omega)
  by_cases h45 : i<48
  · exact checked_range ck6645 (by omega) (by omega)
  by_cases h48 : i<51
  · exact checked_range ck6648 (by omega) (by omega)
  by_cases h51 : i<54
  · exact checked_range ck6651 (by omega) (by omega)
  by_cases h54 : i<57
  · exact checked_range ck6654 (by omega) (by omega)
  by_cases h57 : i<60
  · exact checked_range ck6657 (by omega) (by omega)
  by_cases h60 : i<63
  · exact checked_range ck6660 (by omega) (by omega)
  by_cases h63 : i<66
  · exact checked_range ck6663 (by omega) (by omega)
  exact checked_range ck6666 (by omega) (by omega)
end ShrincsGolfCandidate.Sparse2928.Numeric.G061_066
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.G061_066.k66_ok
