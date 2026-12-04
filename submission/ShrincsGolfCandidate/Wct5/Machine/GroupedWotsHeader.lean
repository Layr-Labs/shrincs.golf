import ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
namespace ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5

theorem header_increment {l tree leaf i : Nat} {cur : Node} (bounded : i+1<16777216) :
    word l tree leaf i cur 0+16777216#64 = word l tree leaf (i+1) cur 0 := by
  let base := TAG_H_WOTS+(l%16)*256+(leaf%4096)*4096
  let high := nodeHiBit cur*281474976710656
  change BitVec.ofNat 64 (base+(i%16777216)*16777216+high)+ BitVec.ofNat 64 16777216 =
    BitVec.ofNat 64 (base+((i+1)%16777216)*16777216+high)
  rw [Nat.mod_eq_of_lt (by omega : i<16777216), Nat.mod_eq_of_lt bounded, Helpers.bv_ofNat_add]
  congr 1
  omega

end ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
