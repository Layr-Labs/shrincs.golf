import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.TailLimbs

open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open RiscvZkvm.Rv64

private abbrev limbBase : Nat := 2 ^ 32

/-- Big-endian view of the limb iteration order of the tail divider. -/
def limbValue : List (BitVec 32) → Nat
  | [] => 0
  | digit :: rest => digit.toNat * limbBase ^ rest.length + limbValue rest

/-- Visit the most significant limb first, propagating each remainder to
    the next digit. The stored quotient words are again 32-bit limbs. -/
def divideLimbs (radix : Nat) : Nat → List (BitVec 32) → Nat × List (BitVec 32)
  | carry, [] => (carry, [])
  | carry, digit :: rest =>
    let wide := carry * limbBase + digit.toNat
    let div := divideLimbs radix (wide % radix) rest
    (div.1, BitVec.ofNat 32 (wide / radix) :: div.2)

private theorem divLimb_bound (radix carry : Nat) (digit : BitVec 32) (hr : 0 < radix)
    (hc : carry < radix) : (carry * limbBase + digit.toNat) / radix < limbBase := by
  apply (Nat.div_lt_iff_lt_mul hr).2
  rw [Nat.mul_comm limbBase radix]
  calc
    carry * limbBase + digit.toNat < (carry + 1) * limbBase := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left digit.isLt _
    _ ≤ radix * limbBase := Nat.mul_le_mul_right _ (by omega)

theorem divideLimbs_reconstruct (radix : Nat) (hr : 0 < radix) (digits : List (BitVec 32))
    (carry : Nat) (hc : carry < radix) :
    let result := divideLimbs radix carry digits
    result.1 < radix ∧ result.2.length = digits.length ∧
      radix * limbValue result.2 + result.1 = carry * limbBase ^ digits.length + limbValue digits := by
  induction digits generalizing carry with
  | nil => simpa [divideLimbs, limbValue] using hc
  | cons digit rest ih =>
    let wide := carry * limbBase + digit.toNat
    let result := divideLimbs radix (wide % radix) rest
    obtain ⟨hl, hm, he⟩ := ih (wide % radix) (Nat.mod_lt _ hr)
    change result.1 < radix ∧ (BitVec.ofNat 32 (wide / radix) :: result.2).length =
      (digit :: rest).length ∧
      radix * limbValue (BitVec.ofNat 32 (wide / radix) :: result.2) + result.1 =
      carry * limbBase ^ (digit :: rest).length + limbValue (digit :: rest)
    have hm' : result.2.length = rest.length := hm
    have hq : wide / radix < 2 ^ 32 := divLimb_bound radix carry digit hr hc
    refine ⟨hl, by simp only [List.length_cons, hm'], ?_⟩
    simp only [limbValue, List.length_cons, hm', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
    have he' : radix * limbValue result.2 + result.1 =
        wide % radix * limbBase ^ rest.length + limbValue rest := he
    have hmul := Nat.div_add_mod wide radix
    calc
      radix * (wide / radix * limbBase ^ rest.length + limbValue result.2) + result.1 =
          (radix * (wide / radix)) * limbBase ^ rest.length +
            (radix * limbValue result.2 + result.1) := by ring
      _ = wide * limbBase ^ rest.length + limbValue rest := by
        rw [he', ← Nat.add_assoc, ← Nat.add_mul, hmul]
      _ = carry * limbBase ^ (rest.length + 1) + (digit.toNat * limbBase ^ rest.length + limbValue rest) := by
        dsimp [wide]
        rw [pow_succ]
        ring

/-- Starting with carry zero returns the ordinary remainder and quotient
    of the represented integer. -/
theorem divMod (radix : Nat) (hr : 0 < radix) (digits : List (BitVec 32)) :
    let result := divideLimbs radix 0 digits
    result.1 = limbValue digits % radix ∧ limbValue result.2 = limbValue digits / radix := by
  let result := divideLimbs radix 0 digits
  obtain ⟨hl, _, he⟩ := divideLimbs_reconstruct radix hr digits 0 hr
  have he' : radix * limbValue result.2 + result.1 = limbValue digits := by
    simpa only [Nat.zero_mul, Nat.zero_add] using he
  change result.1 = limbValue digits % radix ∧ limbValue result.2 = limbValue digits / radix
  constructor
  · rw [← he', Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hl]
  · rw [← he', Nat.mul_add_div hr, Nat.div_eq_of_lt hl, Nat.add_zero]

/-- Drop leading zero quotient limbs while retaining at least one limb
    whenever the supplied representation was nonempty. -/
def trim : List (BitVec 32) → List (BitVec 32)
  | a :: b :: rest => if a = 0#32 then trim (b :: rest) else a :: b :: rest
  | digits => digits

theorem trimValue (digits : List (BitVec 32)) : limbValue (trim digits) = limbValue digits := by
  induction digits with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      simp only [trim]
      split
      · rename_i h
        rw [ih, h]
        simp [limbValue]
      · rfl

/-- One batch division by 139⁴ exposes the next four base-139 digits. -/
theorem batch_digit (digits : List (BitVec 32)) (i : Fin 4) :
    (divideLimbs (139 ^ 4) 0 digits).1 / 139 ^ i.val % 139 =
      limbValue digits / 139 ^ i.val % 139 := by
  rw [(divMod (139 ^ 4) (by decide) digits).1]
  fin_cases i <;> norm_num <;> omega

/-- Each iteration of the divider uses only one RV64 register for the
    concatenated carry and next limb, and its quotient fits the store. -/
theorem wide_word (radix carry : Nat) (digit : BitVec 32)
    (hradix : 0 < radix) (hrange : radix ≤ limbBase) (hc : carry < radix) :
    let wide := (BitVec.ofNat 64 carry <<< 32) ||| digit.zeroExtend 64
    wide.toNat = carry * limbBase + digit.toNat ∧
      (rv64_divu wide (BitVec.ofNat 64 radix)).toNat < limbBase := by
  change radix ≤ 2 ^ 32 at hrange
  have hc64 : carry * 2 ^ 32 < 2 ^ 64 := by omega
  have hr64 : radix < 2 ^ 64 := by omega
  have hsum : digit.toNat + carry * limbBase < 2 ^ 64 := by
    change digit.toNat + carry * 2 ^ 32 < 2 ^ 64
    have := digit.isLt
    omega
  have hcast : BitVec.ofNat 64 digit.toNat = digit.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change (((BitVec.ofNat 64 carry <<< 32) ||| digit.zeroExtend 64).toNat = _) ∧ _
  rw [← hcast, BitVec.or_comm,
    bv_or_shift_eq_add digit.isLt (by decide : 32 ≤ 64) hc64]
  rw [bv_ofNat_toNat_of_lt hsum, rv64_divu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hr64]; omega),
    bv_ofNat_toNat_of_lt hsum, bv_ofNat_toNat_of_lt hr64, Nat.add_comm digit.toNat]
  exact ⟨rfl, divLimb_bound radix carry digit hradix hc⟩

end ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
