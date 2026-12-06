import ShrincsGolfCandidate.F139_2846.Machine.TailLimbs

namespace ShrincsGolfCandidate.F139_2846.Machine.SignDivideMath

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

abbrev limbBase : Nat := 2 ^ 32

abbrev upper (w : Word) : BitVec 32 := (w >>> 32).truncate 32
abbrev lower (w : Word) : BitVec 32 := w.truncate 32

def limbs (lo hi : Word) : List (BitVec 32) := [upper hi, lower hi, upper lo, lower lo]

private theorem upper_toNat (w : Word) : (upper w).toNat = w.toNat / limbBase := by
  simp only [upper, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  change (w.toNat / 2 ^ 32) % 2 ^ 32 = w.toNat / 2 ^ 32
  exact Nat.mod_eq_of_lt (by have := w.isLt; omega)

private theorem lower_toNat (w : Word) : (lower w).toNat = w.toNat % limbBase := by
  simp only [lower, BitVec.truncate, BitVec.toNat_setWidth]

theorem limbs_value (lo hi : Word) :
    TailLimbs.limbValue (limbs lo hi) = hi.toNat * 2 ^ 64 + lo.toNat := by
  have hhi := upper_toNat hi
  have hlo := upper_toNat lo
  simp only [limbs, TailLimbs.limbValue, List.length_cons, List.length_nil, hhi, hlo, lower_toNat]
  change hi.toNat / 2 ^ 32 * (2 ^ 32) ^ 3 + (hi.toNat % 2 ^ 32 * (2 ^ 32) ^ 2 +
    (lo.toNat / 2 ^ 32 * (2 ^ 32) ^ 1 + (lo.toNat % 2 ^ 32 * (2 ^ 32) ^ 0 + 0))) = _
  omega

/-- Long division starts from the high limb of a 128-bit node. The four
    returned limbs are the quotient and the final carried value is the remainder. -/
theorem divMod (lo hi : Word) (d : Nat) (hd : 0 < d) :
    let result := TailLimbs.divideLimbs d 0 (limbs lo hi)
    result.1 = (hi.toNat * 2 ^ 64 + lo.toNat) % d ∧
      TailLimbs.limbValue result.2 = (hi.toNat * 2 ^ 64 + lo.toNat) / d := by
  simpa only [limbs_value] using TailLimbs.divMod d hd (limbs lo hi)

theorem packedNode_value (n : NodeM) :
    (packNodeM n).2.toNat * 2 ^ 64 + (packNodeM n).1.toNat = nodeMToNat n := by
  rw [packNodeM_snd_toNat]
  change (n.2.1.toNat + n.2.2.val * 2 ^ 56) * 2 ^ 64 + n.1.toNat =
    n.1.toNat + 2 ^ 64 * n.2.1.toNat + 2 ^ 120 * n.2.2.val
  ring

/-- Each multiply-subtract in the machine computes the ordinary remainder.
    The product is bounded by the dividend, so no limb is lost in RV64. -/
theorem rem_from_div (x : Word) (d : Nat) (hd : 0 < d) (hd64 : d < 2 ^ 64) :
    x - rv64_divu x (BitVec.ofNat 64 d) * BitVec.ofNat 64 d = BitVec.ofNat 64 (x.toNat % d) := by
  have hdw := bv_ofNat_toNat_of_lt hd64
  have hdiv : rv64_divu x (BitVec.ofNat 64 d) = BitVec.ofNat 64 (x.toNat / d) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ (by rw [hdw]; omega), hdw,
      bv_ofNat_toNat_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)]
  have he := Nat.div_add_mod x.toNat d
  rw [Nat.mul_comm d] at he
  have hp : x.toNat / d * d ≤ x.toNat := by omega
  have hx : BitVec.ofNat 64 x.toNat = x := by simp
  rw [hdiv, ← BitVec.ofNat_mul]
  conv_lhs => lhs; rw [← hx]
  rw [bv_ofNat_sub hp x.isLt, show x.toNat - x.toNat / d * d = x.toNat % d by omega]

end ShrincsGolfCandidate.F139_2846.Machine.SignDivideMath
