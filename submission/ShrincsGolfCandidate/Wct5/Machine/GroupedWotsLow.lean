import ShrincsGolfCandidate.Wct5.Machine.GroupedWotsHeader
namespace ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5

private theorem maskedNat (x : Nat) (hx : x<2^64) :
    ((BitVec.ofNat 64 x >>> 24) &&& 1#64).toNat = (x/2^24)%2 := by
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

private theorem arith (a c hi : Nat) (ha : a<16777216) :
    ((a+c*16777216+hi*281474976710656)/16777216)%2 = c%2 := by
  have factor : a+c*16777216+hi*281474976710656 = a+(c+hi*16777216)*16777216 := by ring
  rw [factor,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt ha,Nat.zero_add]
  calc
    (c+hi*16777216)%2 = (c+(hi*8388608)*2)%2 := by rw [Nat.mul_assoc]
    _ = c%2 := Nat.add_mul_mod_self_right ..

theorem header_low (l tree leaf i : Nat) (cur : Node) :
    (word l tree leaf i cur 0 >>> 24) &&& 1#64 = BitVec.ofNat 64 (i%2) := by
  let a := TAG_H_WOTS + (l%16)*256 + (leaf%4096)*4096
  let c := i % 16777216
  let hi := nodeHiBit cur
  have ha : a < 16777216 := by
    unfold a TAG_H_WOTS
    have h1 := Nat.mod_lt l (by decide : 0<16)
    have h2 := Nat.mod_lt leaf (by decide : 0<4096)
    omega
  have hc : c < 16777216 := Nat.mod_lt _ (by decide)
  have hhi : hi ≤ 1 := by unfold hi nodeHiBit; split <;> decide
  have hs : a+c*16777216+hi*281474976710656 < 18446744073709551616 :=
    calc
      _ ≤ 16777215 + 16777215*16777216 + 1*281474976710656 :=
        Nat.add_le_add (Nat.add_le_add (Nat.le_of_lt_succ ha) (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hc))) (Nat.mul_le_mul_right _ hhi)
      _ < _ := by decide
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 (a+c*16777216+hi*281474976710656) >>> 24) &&& 1#64).toNat = _
  rw [maskedNat _ hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt i (by decide : 0<2)) (by decide : 2<2^64))]
  change (a+c*16777216+hi*281474976710656)/16777216%2 = i%2
  rw [arith a c hi ha]
  exact Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16777216)

end ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
