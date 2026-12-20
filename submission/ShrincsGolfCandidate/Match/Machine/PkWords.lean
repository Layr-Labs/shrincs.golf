-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.PkMath
import ShrincsGolfCandidate.Match.Machine.Slot

namespace ShrincsGolfCandidate.S2769.Machine.Pk
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

theorem noHigh {x : Node} (hx : nodeHiBit x = 0) : x.toNat < 2 ^ 128 := by
  simp only [nodeHiBit, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq] at hx
  have := x.isLt
  split_ifs at hx <;> omega

theorem limb1 (x : Node) (hx : nodeHiBit x = 0) :
    (nodeLo1 x).toNat = x.toNat / 2^64 := by
  have := noHigh hx
  rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

def rem5 (x : Word) := rv64_remu x 5#64
theorem rem5_nat (x : Word) : (rem5 x).toNat = x.toNat % 5 :=
  rv64_remu_toNat x 5#64 (by decide)

theorem residue_sum (a b : Node) (ha : nodeHiBit a = 0) (hb : nodeHiBit b = 0) :
    rem5 (((nodeLo0 a >>> 19) + (nodeLo0 b >>> 19)) +
      ((rem5 (nodeLo1 a) + rem5 (nodeLo1 b)) <<< 1)) =
      BitVec.ofNat 64 (pkSumOf a b) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt ((pkSumOf_lt a b).trans (by decide))]
  change _ = (a.toNat / 2^19 + b.toNat / 2^19) % 5
  conv_rhs => rw [Nat.add_mod, ← nodeResidue_eq, ← nodeResidue_eq]
  simp only [rem5_nat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, limb1 a ha, limb1 b hb,
    nodeLo0, BitVec.extractLsb'_toNat, pow_zero, Nat.div_one, nodeResidue]
  conv_rhs => rw [← Nat.add_mod]
  congr 1
  rw [Nat.mod_eq_of_lt (a := _ + _ / 2^19) (by omega),
    Nat.mod_eq_of_lt (a := _ % 5 + _ % 5) (by omega),
    Nat.mod_eq_of_lt (a := _ * 2^1) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

def curRem (x : Node) : Word :=
  rem5 ((nodeLo0 x >>> 19) + (rem5 (nodeLo1 x) <<< 1))

theorem curRem_nat (x : Node) (hx : nodeHiBit x = 0) :
    (curRem x).toNat = x.toNat / 2^19 % 5 := by
  rw [← nodeResidue_eq]
  simp only [curRem, rem5_nat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, limb1 x hx,
    nodeLo0, BitVec.extractLsb'_toNat, pow_zero, Nat.div_one, nodeResidue]
  congr 1
  rw [Nat.mod_eq_of_lt (a := _ * 2^1) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem missing (a b : Word) (x : Node) (hx : nodeHiBit x = 0) :
    (rem5 (rem5 a + rem5 b + 5#64 - curRem x) <<< 19) =
      BitVec.ofNat 64 ((((a.toNat % 5 + b.toNat % 5) % 5 % 5 + 5 -
        x.toNat / 2^19 % 5) % 5) * 2^19) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, rem5_nat, BitVec.toNat_sub,
    BitVec.toNat_add, BitVec.toNat_ofNat, curRem_nat x hx]
  omega

def carry (x y : Word) : Word := if (x + y).ult y then 1 else 0

end ShrincsGolfCandidate.S2769.Machine.Pk
