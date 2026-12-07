import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMj

/-!
# `M167_2832` (`B_7884_E10`) Split-Leaf (`Vs sne`) Complete Kernel Certificates (`PairDPKSplitGrids.lean`)

Assembles all 32 canonical `(is0, v1, v2)` (`v1 ≤ v2`, `v1 + v2 ≤ 6`) pure-`Nat` kernel certificates
from the sequentially chained low-RAM shards `PairDPKSplitGrids0a..Mj` into `checkV1V2Nat_all`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

theorem checkV1V2Nat_all (is0 : Bool) (v1 v2 : Nat) (h12 : v1 ≤ v2) (hsum : v1 + v2 ≤ 6) :
    checkV1V2Nat is0 v1 v2 = true := by
  cases is0
  · match v1, v2 with
    | 0, 0 => exact check_Ma_grp
    | 0, 1 => exact check_Mb_grp
    | 0, 2 => exact check_Mc_grp
    | 0, 3 => exact check_Md_grp
    | 0, 4 => exact check_Me_grp
    | 0, 5 => exact check_Mf_grp
    | 0, 6 => exact check_Mg_grp
    | 0, _ + 7 => omega
    | 1, 0 => omega
    | 1, 1 => exact check_M_11
    | 1, 2 => exact check_M_12
    | 1, 3 => exact check_M_13
    | 1, 4 => exact check_M_14
    | 1, 5 => exact check_M_15
    | 1, _ + 6 => omega
    | 2, 0 | 2, 1 => omega
    | 2, 2 => exact check_M_22
    | 2, 3 => exact check_M_23
    | 2, 4 => exact check_M_24
    | 2, _ + 5 => omega
    | 3, 0 | 3, 1 | 3, 2 => omega
    | 3, 3 => exact check_M_33
    | 3, _ + 4 => omega
    | _ + 4, _ => omega
  · match v1, v2 with
    | 0, 0 => exact check_0_00
    | 0, 1 => exact check_0_01
    | 0, 2 => exact check_0_02
    | 0, 3 => exact check_0_03
    | 0, 4 => exact check_0_04
    | 0, 5 => exact check_0_05
    | 0, 6 => exact check_0_06
    | 0, _ + 7 => omega
    | 1, 0 => omega
    | 1, 1 => exact check_0p_grp
    | 1, 2 => exact check_0q_grp
    | 1, 3 => exact check_0_13
    | 1, 4 => exact check_0_14
    | 1, 5 => exact check_0_15
    | 1, _ + 6 => omega
    | 2, 0 | 2, 1 => omega
    | 2, 2 => exact check_0_22
    | 2, 3 => exact check_0_23
    | 2, 4 => exact check_0_24
    | 2, _ + 5 => omega
    | 3, 0 | 3, 1 | 3, 2 => omega
    | 3, 3 => exact check_0_33
    | 3, _ + 4 => omega
    | _ + 4, _ => omega

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
