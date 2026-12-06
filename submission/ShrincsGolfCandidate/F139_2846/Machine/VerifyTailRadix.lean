import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailValue
import ShrincsGolfCandidate.F139_2846.WireLayout

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTailRadix

open ShrincsGolfCandidate.F139_2846.WireLayout
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs

/-- The machine removes 43 groups of four base-139 digits and then
    one final digit before popping the other fields. -/
def popRadices : List Nat :=
  List.replicate 43 (139 ^ 4) ++ 139 :: tailRadices.drop 1

theorem popRadices_prod : popRadices.prod = TAIL_LIMIT := by decide

theorem prefix_product (j : Nat) (hj : j ≤ 43) :
    (popRadices.take j).prod = 139 ^ (4 * j) := by
  unfold popRadices
  rw [List.take_append_of_le_length (by simpa)]
  simp only [List.take_replicate, List.prod_replicate, Nat.min_eq_left hj, pow_mul]

/-- Every digit in the grouped remainder is the corresponding digit of
    the original tail, including when that tail fails the eventual range check. -/
theorem batch_digit (tail j : Nat) (hj : j < 43) (i : Fin 4) :
    ((tail / (popRadices.take j).prod) % 139 ^ 4) / 139 ^ i.val % 139 =
      tail / 139 ^ (4 * j + i.val) % 139 := by
  rw [prefix_product j hj.le, pow_add, ← Nat.div_div_eq_div_mul]
  let n := tail / 139 ^ (4 * j)
  change n % 139 ^ 4 / 139 ^ i.val % 139 = n / 139 ^ i.val % 139
  fin_cases i <;> norm_num <;> omega

/-- The last quotient fits the simplex rank field exactly when the
    full tail is below the mixed-radix encoding limit. -/
theorem rank_valid (tail : Nat) :
    tail / (popRadices.take 54).prod < Simplex.simplexCard ↔ tail < TAIL_LIMIT := by
  have hp : 0 < (popRadices.take 54).prod := by decide
  rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]
  exact Iff.of_eq (congrArg (tail < ·) (by decide : (popRadices.take 54).prod * Simplex.simplexCard = TAIL_LIMIT))

/-- The number of active limbs for each batch is bounded from the original
    174-byte width and the product of the preceding batch radices. -/
def limbLimit (j : Nat) : Nat := (1392 - 28 * j + 31) / 32

private theorem limbLimit_check (j : Nat) (hj : j ≤ 43) :
    0 < limbLimit j ∧
      2 ^ 1392 ≤ 139 ^ (4 * j) * (2 ^ 32) ^ limbLimit j := by
  have hh : 1392 ≤ 28 * j + 32 * limbLimit j := by unfold limbLimit; omega
  refine ⟨by unfold limbLimit; omega, ?_⟩
  calc
    2 ^ 1392 ≤ (2 : Nat) ^ (28 * j + 32 * limbLimit j) :=
      Nat.pow_le_pow_right (by decide) hh
    _ = ((2 : Nat) ^ 28) ^ j * ((2 : Nat) ^ 32) ^ limbLimit j := by
      rw [pow_add, pow_mul, pow_mul]
    _ ≤ 139 ^ (4 * j) * (2 ^ 32) ^ limbLimit j := by
      rw [pow_mul 139 4 j]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

theorem batch_limbs (tail : Nat) (hTail : tail < 2 ^ 1392)
    (j : Nat) (hj : j ≤ 43) (digits : List (BitVec 32))
    (hNorm : VerifyTailValue.Normalized digits)
    (hValue : limbValue digits = tail / (popRadices.take j).prod) :
    digits.length ≤ limbLimit j := by
  obtain ⟨hl, hm⟩ := limbLimit_check j hj
  apply VerifyTailValue.length_le_of_lt digits _ hl hNorm
  rw [hValue, prefix_product j hj]
  exact Nat.div_lt_of_lt_mul (hTail.trans_le (by simpa only [Nat.mul_comm] using hm))

/-- The selected remainder at a machine pop equals the remainder obtained
    after dividing by the product of all earlier radices. -/
def popDigit (tail : Nat) (i : Fin 54) : Nat :=
  tail / (popRadices.take i.val).prod % popRadices[i.val]'(by
    have := i.isLt
    change i.val < 55
    omega)

theorem final139 (tail : Nat) : popDigit tail 43 = tail / 139 ^ 172 % 139 := by
  change tail / (popRadices.take 43).prod % 139 = _
  rw [prefix_product 43 (by decide)]

/-- The fast 139⁴ pops refine the single base-139 field of the wire
    decoder. Each quotient, counter and simplex field has its own pop. -/
theorem wire_fields (tail : Nat) (ht : tail < TAIL_LIMIT) :
    let fields := tailEquiv.symm ⟨tail, ht⟩
    let d := fields.1
    let salt := fields.2.1
    let q0 := fields.2.2.1
    let q1 := fields.2.2.2.1
    let q2 := fields.2.2.2.2.1
    let q3 := fields.2.2.2.2.2.1
    let qt := fields.2.2.2.2.2.2.1
    let r0 := fields.2.2.2.2.2.2.2.1
    let r1 := fields.2.2.2.2.2.2.2.2.1
    let r2 := fields.2.2.2.2.2.2.2.2.2.1
    let r3 := fields.2.2.2.2.2.2.2.2.2.2.1
    let simplex := fields.2.2.2.2.2.2.2.2.2.2.2.1
    d.val = tail % (139 ^ 173) ∧ salt.val = popDigit tail 44 ∧
      q0.val = popDigit tail 45 ∧ q1.val = popDigit tail 46 ∧ q2.val = popDigit tail 47 ∧
      q3.val = popDigit tail 48 ∧ qt.val = popDigit tail 49 ∧ r0.val = popDigit tail 50 ∧
      r1.val = popDigit tail 51 ∧ r2.val = popDigit tail 52 ∧ r3.val = popDigit tail 53 ∧
      simplex.val = tail / (popRadices.take 54).prod := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tail / (139 ^ 173) / 2 % 43886 = popDigit tail 45
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change tail / (139 ^ 173) / 2 / 43886 % 44908 = popDigit tail 46
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change tail / (139 ^ 173) / 2 / 43886 / 44908 % 54093 = popDigit tail 47
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change tail / (139 ^ 173) / 2 / 43886 / 44908 / 54093 % 56611 = popDigit tail 48
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change tail / (139 ^ 173) / 2 / 43886 / 44908 / 54093 / 56611 % 1758 = popDigit tail 49
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change tail / (139 ^ 173) / 2 / 43886 / 44908 / 54093 / 56611 / 1758 % 26570 = popDigit tail 50
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change tail / (139 ^ 173) / 2 / 43886 / 44908 / 54093 / 56611 / 1758 / 26570 % 25965 = popDigit tail 51
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change tail / (139 ^ 173) / 2 / 43886 / 44908 / 54093 / 56611 / 1758 / 26570 / 25965 % 21556 = popDigit tail 52
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change tail / (139 ^ 173) / 2 / 43886 / 44908 / 54093 / 56611 / 1758 / 26570 / 25965 / 21556 % 20597 = popDigit tail 53
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · let scale := (popRadices.take 54).prod
    change (tail / (139 ^ 173) / 2 / 43886 / 44908 / 54093 / 56611 / 1758 / 26570 /
      25965 / 21556 / 20597) % Simplex.simplexCard = tail / scale
    have he : tail / (139 ^ 173) / 2 / 43886 / 44908 / 54093 / 56611 / 1758 / 26570 /
        25965 / 21556 / 20597 = tail / scale := by
      simp only [Nat.div_div_eq_div_mul]
      rfl
    rw [he, Nat.mod_eq_of_lt ((rank_valid tail).mpr ht)]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTailRadix
