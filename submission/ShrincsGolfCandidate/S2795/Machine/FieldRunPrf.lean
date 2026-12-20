-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Machine.FieldRunDiv

/-! # Lane F, part 3: the PRF calls of `coefs` -/

namespace ShrincsGolfCandidate.S2795.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### The answers as limbs -/

theorem joinAns_lt : ∀ as : List (BitVec 256), joinAns as < 2 ^ (64 * (4 * as.length))
  | [] => by simp [joinAns]
  | a :: as => by
    have h := joinAns_lt as
    have ha := a.isLt
    rw [joinAns, List.length_cons, show 64 * (4 * (as.length + 1)) = 256 + 64 * (4 * as.length) by ring, pow_add]
    generalize 2 ^ (64 * (4 * as.length)) = B at *
    omega

theorem joinAns_limb : ∀ (as : List (BitVec 256)) (j i : Nat), j < as.length → i < 4 →
    BitVec.ofNat 64 (joinAns as / 2 ^ (64 * (4 * j + i))) = (as.getD j 0).extractLsb' (64 * i) 64
  | a :: as, 0, i, _, hi => by
    apply BitVec.eq_of_toNat_eq
    rw [joinAns, List.getD_cons_zero, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    interval_cases i <;> simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul] <;> omega
  | a :: as, j + 1, i, hj, hi => by
    have ha := a.isLt
    rw [List.getD_cons_succ, ← joinAns_limb as j i (by simpa using hj) hi, joinAns, show 64 * (4 * (j + 1) + i) = 256 + 64 * (4 * j + i) by ring, pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

/-! ### One call -/

private def cfP1 : List (BitVec 32) := (CODE_coefs.drop 39).take 1
private def cfP2 : List (BitVec 32) := (CODE_coefs.drop 41).take 5
shrincs_block cfSymP1 := symRun {} cfP1 0x1000#64 30
shrincs_block cfSymP2 := symRun {} cfP2 0x1000#64 30
/-! ### All calls -/

end ShrincsGolfCandidate.S2795.Machine.FieldRun
