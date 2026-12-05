import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.Machine.SignBase

/-!
# Wave 9B Tier 1B `init_tables` (`SignTablesAndCtrs.lean`)

`initTables_spec`: `init_tables` (`173` insns, shared between `signImage` and `verifyImage`, `173` steps, `173` cycles)
writes `ADDR_CCAP[0..6] = [3, 4, 5, 6, 7, 7, 8]` and the per-layer `HT_PARAMS[l]` (stride `128 B`):
`+0 h`, `+8 L`, `+16 w`, `+24 V`, `+32 N_lo`, `+40 N_hi`, `+48 N_top40 = N_hi >> 8`,
`+56 KH_T = WOTS_HIT_K * htCarryT l`, `+64 htMaxCtr l`, `+72 OB_l = 13 + htOthBase l`,
`+80 N_l = htN l`, `+88 htCarrySqRadix l`, `+96 htCarryMaxQ l`, `+104 AB_l = 141 + htAuthBase l`,
`+112 htCarryT l`, `+120 htCarryRawBits l - 64`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### `init_tables` (`173` insns) -/

/-- `ADDR_CCAP[0..6]` holds `bgsCap j` (`[3, 4, 5, 6, 7, 7, 8]`). -/
def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- `ADDR_HT_PARAMS[l]` (`stride = 128 B`, `l = 0..3`) holds all `16` layer parameters. -/
def HtParamsTableAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 32#64) = BitVec.ofNat 64 (N_HTX l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 72) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 88#64) = BitVec.ofNat 64 (htCarrySqRadix l) ∧
    s.getMem (b + 96#64) = BitVec.ofNat 64 (htCarryMaxQ l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase l) ∧
    s.getMem (b + 112#64) = BitVec.ofNat 64 (htCarryT l) ∧
    s.getMem (b + 120#64) = BitVec.ofNat 64 (htCarryRawBits l - 64)

/-- Registers clobbered by `init_tables`. -/
def initTablesClob : List Reg := [.x5, .x6, .x7]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

theorem testBit_add_mul_two_pow {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [← nat_lor_eq_add_of_shift ha, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · rw [if_pos hik, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · rw [if_neg hik, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_or]

theorem testBit_of_lt_two_pow {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

end ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs
