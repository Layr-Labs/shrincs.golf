import ShrincsGolfCandidate.F139_2846.Machine.TailLimbs

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

abbrev base : Nat := 2 ^ 32

/-- The signer visits its base-2^32 limbs in increasing address order. -/
def value : List (BitVec 32) → Nat
  | [] => 0
  | x :: xs => x.toNat + base * value xs

/-- Multiply by a small radix, starting with the new digit as the carry.
    The returned carry is the amount beyond the fixed limb array. -/
def push (radix : Nat) : Nat → List (BitVec 32) → Nat × List (BitVec 32)
  | carry, [] => (carry, [])
  | carry, x :: xs =>
    let wide := x.toNat * radix + carry
    let rest := push radix (wide / base) xs
    (rest.1, BitVec.ofNat 32 wide :: rest.2)

theorem nextCarry_lt (radix carry : Nat) (x : BitVec 32) (hc : carry < radix) :
    (x.toNat * radix + carry) / base < radix := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < base)).2
  calc
    x.toNat * radix + carry < (x.toNat + 1) * radix := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left hc _
    _ ≤ radix * base := by
      rw [Nat.mul_comm radix base]
      exact Nat.mul_le_mul_right _ (by have := x.isLt; change _ ≤ 2 ^ 32; omega)

/-- The limb updates preserve the low part of radix multiplication, and the
    final carry accounts for every higher bit. -/
theorem push_reconstruct (radix carry : Nat) (xs : List (BitVec 32)) (hc : carry < radix) :
    let result := push radix carry xs
    result.1 < radix ∧ result.2.length = xs.length ∧
      result.1 * base ^ xs.length + value result.2 = value xs * radix + carry := by
  induction xs generalizing carry with
  | nil => simpa [push, value] using hc
  | cons x xs ih =>
    let wide := x.toNat * radix + carry
    let result := push radix (wide / base) xs
    obtain ⟨hl, hm, he⟩ := ih (wide / base) (nextCarry_lt radix carry x hc)
    change result.1 < radix ∧ (BitVec.ofNat 32 wide :: result.2).length = (x :: xs).length ∧
      result.1 * base ^ (x :: xs).length + value (BitVec.ofNat 32 wide :: result.2) =
        value (x :: xs) * radix + carry
    change result.2.length = xs.length at hm
    refine ⟨hl, by simp only [List.length_cons, hm], ?_⟩
    simp only [List.length_cons, pow_succ, value, BitVec.toNat_ofNat]
    have hwide : base * (wide / base) + wide % base = wide := Nat.div_add_mod wide base
    calc
      result.1 * (base ^ xs.length * base) + (wide % base + base * value result.2) =
          base * (result.1 * base ^ xs.length + value result.2) + wide % base := by ring
      _ = base * (value xs * radix + wide / base) + wide % base := by rw [he]
      _ = base * (value xs * radix) + (base * (wide / base) + wide % base) := by ring
      _ = (x.toNat + base * value xs) * radix + carry := by rw [hwide]; dsimp [wide]; ring

/-- If the accumulated tail fits the limb array, radix multiplication and
    insertion of the digit are exact. -/
theorem push_exact (radix digit : Nat) (xs : List (BitVec 32)) (hd : digit < radix)
    (hfit : value xs * radix + digit < base ^ xs.length) :
    (push radix digit xs).1 = 0 ∧ value (push radix digit xs).2 = value xs * radix + digit := by
  have he := (push_reconstruct radix digit xs hd).2.2
  have hzero : (push radix digit xs).1 = 0 := by
    by_contra hn
    have hc : 1 ≤ (push radix digit xs).1 := Nat.pos_of_ne_zero hn
    have hm := Nat.mul_le_mul_right (base ^ xs.length) hc
    rw [Nat.one_mul] at hm
    omega
  rw [hzero, Nat.zero_mul, Nat.zero_add] at he
  exact ⟨hzero, he⟩

/-- A single RV64 multiply-add has room for a 32-bit limb and carry. Its
    store and right shift produce the new limb and propagated carry. -/
theorem update_word (radix carry : Nat) (x : BitVec 32)
    (hr : radix ≤ base) (hc : carry < radix) :
    let wide := x.toNat * radix + carry
    let reg := x.zeroExtend 64 * BitVec.ofNat 64 radix + BitVec.ofNat 64 carry
    reg.truncate 32 = BitVec.ofNat 32 wide ∧ reg >>> 32 = BitVec.ofNat 64 (wide / base) := by
  let wide := x.toNat * radix + carry
  have hwide : wide < 2 ^ 64 := by
    calc
      wide < (x.toNat + 1) * radix := by
        dsimp only [wide]
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left hc _
      _ ≤ base * base := Nat.mul_le_mul (by have := x.isLt; change _ ≤ 2 ^ 32; omega) hr
  have hreg : x.zeroExtend 64 * BitVec.ofNat 64 radix + BitVec.ofNat 64 carry =
      BitVec.ofNat 64 wide := by
    have he : x.zeroExtend 64 = BitVec.ofNat 64 x.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [he, ← BitVec.ofNat_mul, bv_ofNat_add]
  rw [hreg]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt hwide, BitVec.toNat_ofNat, wide]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hwide, Nat.shiftRight_eq_div_pow]
    rw [bv_ofNat_toNat_of_lt ((Nat.div_le_self ..).trans_lt hwide)]

end ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs
