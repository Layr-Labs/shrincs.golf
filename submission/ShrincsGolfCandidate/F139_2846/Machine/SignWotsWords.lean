import ShrincsGolfCandidate.F139_2846.Machine.SignWotsRankRun

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsWords

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

open private append_nat twoLimbMod from ShrincsGolfCandidate.F139_2846.Machine.SignWotsRankRun

private theorem mulhu_toNat (x y : Word) :
    (rv64_mulhu x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have hxy : x.toNat * y.toNat < 2 ^ 128 :=
    (Nat.mul_lt_mul_of_lt_of_le x.isLt y.isLt.le (by decide : 0 < 2 ^ 64)).trans_eq (by decide)
  unfold rv64_mulhu
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128), Nat.mod_eq_of_lt hxy]
  omega

/-- Multiply two 128-bit values in low/high limbs, dropping the high half
    of the full product as the RV64 routines do. -/
theorem mul_limbs (a b c d : Word) :
    ((rv64_mulhu b d + a * d + b * c) ++ (b * d)) = (a ++ b) * (c ++ d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [append_nat, BitVec.toNat_add, BitVec.toNat_mul, mulhu_toNat]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  let m := 2 ^ 64
  let low := b.toNat * d.toNat
  let high := low / m + a.toNat * d.toNat + b.toNat * c.toNat
  have hn : (a.toNat * m + b.toNat) * (c.toNat * m + d.toNat) =
      high * m + low % m + m * m * (a.toNat * c.toNat) := by
    have hLow := Nat.mod_add_div low m
    calc
      _ = (a.toNat * d.toNat + b.toNat * c.toNat) * m + low + m * m * (a.toNat * c.toNat) := by
        dsimp only [low]
        ring
      _ = (a.toNat * d.toNat + b.toNat * c.toNat) * m + (low % m + m * (low / m)) + m * m * (a.toNat * c.toNat) := by
        rw [hLow]
      _ = _ := by dsimp only [high]; ring
  change high % m * m + low % m =
    ((a.toNat * m + b.toNat) * (c.toNat * m + d.toNat)) % 2 ^ (64 + 64)
  rw [hn, show m * m = 2 ^ (64 + 64) by decide, Nat.add_mul_mod_self_left,
    twoLimbMod _ _ (Nat.mod_lt low (by decide))]

/-- The low-limb carry accounts for the high word of an addition. -/
theorem add_limbs (a b c d : Word) :
    ((a + c + (if (b + d).ult d then 1#64 else 0#64)) ++ (b + d)) = (a ++ b) + (c ++ d) := by
  let carry : Word := if (b + d).ult d then 1#64 else 0#64
  let low := b + d
  have hlow : b.toNat + d.toNat = low.toNat + carry.toNat * 2 ^ 64 := by
    have hb := b.isLt
    have hd := d.isLt
    simp only [carry, low, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    split <;> simp only [BitVec.toNat_ofNat] <;> omega
  change ((a + c + carry) ++ low) = (a ++ b) + (c ++ d)
  apply BitVec.eq_of_toNat_eq
  simp only [append_nat, BitVec.toNat_add, Nat.mod_add_mod]
  rw [show a.toNat * 2 ^ 64 + b.toNat + (c.toNat * 2 ^ 64 + d.toNat) =
    (a.toNat + c.toNat + carry.toNat) * 2 ^ 64 + low.toNat by
      calc
        _ = (a.toNat + c.toNat) * 2 ^ 64 + (b.toNat + d.toNat) := by ring
        _ = _ := by rw [hlow]; ring,
    twoLimbMod _ _ low.isLt]

/-- Join the two shifted limbs, including the bits carried into the high
    word. The machine uses this form because the shift is below 64. -/
theorem shift_limbs (hi lo : Word) (k : Nat) (hk : k < 64) :
    (((hi <<< k) ||| ((lo >>> 1) >>> (63 - k))) ++ (lo <<< k)) = (hi ++ lo) <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]
  have h128 : i < 128 := hi'
  have iLo : i - 64 < 64 := by omega
  by_cases hlo : i < 64
  · have hh : i - k < 64 := by omega
    simp [hlo, hh, h128]
  · have hk' : k ≤ i := by omega
    by_cases hhi : 64 ≤ i - k
    · have hAdd : i - 64 - k = i - k - 64 := by omega
      have hCross : 1 + (63 - k + (i - 64)) = i - k := by omega
      rw [if_neg (by omega : ¬ i < 64)]
      have hz : lo.getLsbD (i - k) = false := BitVec.getLsbD_of_ge lo _ hhi
      simp [h128, iLo, hhi, hlo, hAdd, hCross, hz, show ¬ i < k by omega,
        show ¬ i - 64 < k by omega, show ¬ i - k < 64 by omega]
    · have hCross : 1 + (63 - k + (i - 64)) = i - k := by omega
      have hn : i - 64 < k := by omega
      have hh : i - k < 64 := by omega
      simp [h128, iLo, hlo, hCross, hn, hh, show ¬ i < k by omega]

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsWords
