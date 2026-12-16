-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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

theorem join_limbs (u r : Nat) (hu : u < 27 * 2^101) (hr : r < 5) (x : Node) :
    let a := BitVec.ofNat 64 (u * 2^19)
    let b := BitVec.ofNat 64 (u * 2^19 / 2^64)
    let c := BitVec.ofNat 64 (r * 2^19)
    let y := joined ((u * 5 + r) * 2^19) 19 x
    ((a * 5#64 + c) ||| ((nodeLo0 x <<< 45) >>> 45)) = nodeLo0 y ∧
    b * 5#64 + rv64_mulhu a 5#64 + carry (a * 5#64) c = nodeLo1 y ∧ nodeHiBit y = 0 := by
  intro a b c y
  have hm := u128_mul_add_merkle (rem := u * 2^19) (T := 5) (carry := r * 2^19)
    (by decide) (by omega) (by omega)
  have he : BitVec.ofNat 64 (u * 2^19 % 2^64) = a :=
    BitVec.eq_of_toNat_eq (by simp [a])
  have eq : u * 2^19 * 5 + r * 2^19 = (u * 5 + r) * 2^19 := by omega
  have h0 := hm.1
  have h1 := hm.2.1
  rw [he, eq] at h0 h1
  have mask : ((nodeLo0 x <<< 45) >>> 45) = BitVec.ofNat 64 (2^19 - 1) &&& nodeLo0 x := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by decide), BitVec.and_comm, bv_and_mask_toNat _ _ (by decide)]
  have hn := join_words (v := (u * 5 + r) * 2^19) (b := 19) (by decide) (by omega) (by omega) x
  refine ⟨?_, ?_, hn.2.2⟩
  · rw [mask, ← hn.1]
    exact congrArg (· ||| _) (h0.trans (BitVec.eq_of_toNat_eq (by simp)))
  · rw [← hn.2.1, BitVec.add_comm (b * 5#64)]
    exact h1

end ShrincsGolfCandidate.S2769.Machine.Pk
