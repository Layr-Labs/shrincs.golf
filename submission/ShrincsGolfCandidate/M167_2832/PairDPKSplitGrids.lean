import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMr
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0b
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0d
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0f
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0h
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0j
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0l
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0n
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0p
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0q
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0r
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0s
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMb
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMd
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMf
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMh
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMj
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMl
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMn
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMp
import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMq

/-!
# `M167_2832` (`WLAW 0ML 512/2048/512`) Split-Leaf (`Vs sne`) Complete Kernel Certificates (`PairDPKSplitGrids.lean`)

Assembles all 32 canonical `(is0, v1, v2)` (`v1 ≤ v2`, `v1 + v2 ≤ 6`) pure-`Nat` kernel certificates
from the sequentially chained low-RAM shards `PairDPKSplitGrids0a..Mr` into `checkV1V2Nat_all`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

theorem checkV1V2Nat_all (is0 : Bool) (v1 v2 : Nat) (h12 : v1 ≤ v2) (hsum : v1 + v2 ≤ 6) :
    checkV1V2Nat is0 v1 v2 = true := by
  have hv1 : v1 ≤ 3 := by omega
  cases is0
  · interval_cases v1
    · have hv2 : v2 ≤ 6 := by omega
      interval_cases v2
      · exact check_M_00
      · exact check_M_01
      · exact check_M_02
      · exact check_M_03
      · exact check_M_04
      · exact check_M_05
      · exact check_M_06
    · have hv2 : v2 ≤ 5 := by omega
      interval_cases v2
      · exact check_M_11
      · exact check_M_12
      · exact check_M_13
      · exact check_M_14
      · exact check_M_15
    · have hv2 : v2 ≤ 4 := by omega
      interval_cases v2
      · exact check_M_22
      · exact check_M_23
      · exact check_M_24
    · have hv2 : v2 = 3 := by omega
      subst hv2; exact check_M_33
  · interval_cases v1
    · have hv2 : v2 ≤ 6 := by omega
      interval_cases v2
      · exact check_0_00
      · exact check_0_01
      · exact check_0_02
      · exact check_0_03
      · exact check_0_04
      · exact check_0_05
      · exact check_0_06
    · have hv2 : v2 ≤ 5 := by omega
      interval_cases v2
      · exact check_0_11
      · exact check_0_12
      · exact check_0_13
      · exact check_0_14
      · exact check_0_15
    · have hv2 : v2 ≤ 4 := by omega
      interval_cases v2
      · exact check_0_22
      · exact check_0_23
      · exact check_0_24
    · have hv2 : v2 = 3 := by omega
      subst hv2; exact check_0_33

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
