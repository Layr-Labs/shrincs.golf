import ShrincsGolfCandidate.F139_2846.Machine.SignDivideMath

namespace ShrincsGolfCandidate.F139_2846.Machine.SignDivide

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignDivideMath

set_option maxRecDepth 8000

/-- Concatenate a remainder and the next limb of the dividend. -/
def appendLimb (carry digit : Word) : Word := (carry <<< 32) ||| digit

private theorem toNat_appendLimb (carry digit : Word) (hc : carry.toNat < limbBase)
    (hd : digit.toNat < limbBase) :
    (appendLimb carry digit).toNat = carry.toNat * limbBase + digit.toNat := by
  have he : carry.toNat * 2 ^ 32 < 2 ^ 64 := by change carry.toNat < 2 ^ 32 at hc; omega
  have hs : digit.toNat + carry.toNat * 2 ^ 32 < 2 ^ 64 := by
    change digit.toNat < 2 ^ 32 at hd; omega
  unfold appendLimb
  rw [← show BitVec.ofNat 64 carry.toNat = carry from by simp, ← show BitVec.ofNat 64 digit.toNat = digit from by simp, BitVec.or_comm,
    bv_or_shift_eq_add hd (by decide : 32 ≤ 64) he, bv_ofNat_toNat_of_lt hs, Nat.add_comm,
    bv_ofNat_toNat_of_lt carry.isLt, bv_ofNat_toNat_of_lt digit.isLt]

/-- Quotient limbs fit in 32 bits when the incoming carry is a remainder. -/
private theorem divideLimb (carry digit : Word) (d : Nat) (hd : 0 < d)
    (hmax : d ≤ limbBase) (hc : carry.toNat < d) (hx : digit.toNat < limbBase) :
    let wide := appendLimb carry digit
    let dw := BitVec.ofNat 64 d
    let q := rv64_divu wide dw
    let rem := wide - q * dw
    q.toNat < limbBase ∧ rem.toNat < d ∧
      d * q.toNat + rem.toNat = carry.toNat * limbBase + digit.toNat := by
  dsimp only
  have h64 : d < 2 ^ 64 := by change d ≤ 2 ^ 32 at hmax; omega
  have hw := toNat_appendLimb carry digit (hc.trans_le hmax) hx
  rw [rem_from_div _ d hd h64, rv64_divu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt h64]; omega),
    bv_ofNat_toNat_of_lt h64, bv_ofNat_toNat_of_lt ((Nat.mod_lt _ hd).trans h64), hw]
  refine ⟨(Nat.div_lt_iff_lt_mul hd).2 ?_, Nat.mod_lt _ hd, Nat.div_add_mod _ _⟩
  rw [Nat.mul_comm limbBase d]
  calc
    carry.toNat * limbBase + digit.toNat < (carry.toNat + 1) * limbBase := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left hx _
    _ ≤ d * limbBase := Nat.mul_le_mul_right _ (by omega)

abbrev high (w : Word) : Word := w >>> 32
abbrev low (w : Word) : Word := (w.truncate 32).zeroExtend 64

theorem toNat_high (w : Word) : (high w).toNat = w.toNat / limbBase := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem toNat_low (w : Word) : (low w).toNat = w.toNat % limbBase := by
  change ((w.setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 2 ^ 32)).trans (by decide))]

private theorem append_zero (w : Word) : appendLimb 0#64 w = w := by simp [appendLimb]

def remainder (w d : Word) : Word := w - rv64_divu w d * d

abbrev wide₂ (hi d : Word) : Word := appendLimb (remainder (high hi) d) (low hi)

abbrev wide₁ (lo hi d : Word) : Word := appendLimb (remainder (wide₂ hi d) d) (high lo)

abbrev wide₀ (lo hi d : Word) : Word := appendLimb (remainder (wide₁ lo hi d) d) (low lo)

/-- Word-level outputs of the straight-line node divider. -/
def divideWords (lo hi d : Word) : Word × Word × Word :=
  let q₁ := rv64_divu (wide₁ lo hi d) d
  (appendLimb q₁ (rv64_divu (wide₀ lo hi d) d),
    appendLimb (rv64_divu (high hi) d) (rv64_divu (wide₂ hi d) d) ||| (q₁ >>> 32),
    remainder (wide₀ lo hi d) d)

/-- The two quotient words and the remainder reconstruct unsigned division
    of the full 128-bit input. -/
theorem divideWords_correct (lo hi : Word) (d : Nat) (hd : 0 < d) (hb : d ≤ limbBase) :
    let (qlo, qhi, r) := divideWords lo hi (BitVec.ofNat 64 d)
    r.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) % d ∧
      qhi.toNat * 2 ^ 64 + qlo.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / d := by
  let dw := BitVec.ofNat 64 d
  let w3 := high hi
  let w2 := appendLimb (remainder w3 dw) (low hi)
  let w1 := appendLimb (remainder w2 dw) (high lo)
  let w0 := appendLimb (remainder w1 dw) (low lo)
  let q (w : Word) := (rv64_divu w dw).toNat
  let r (w : Word) := (remainder w dw).toNat
  have high_lt (w : Word) : (high w).toNat < limbBase := by
    rw [toNat_high]; have := w.isLt; change w.toNat / 2 ^ 32 < 2 ^ 32; omega
  have low_lt (w : Word) : (low w).toNat < limbBase := by
    rw [toNat_low]; exact Nat.mod_lt _ (by decide)
  have ⟨hq3, hr3, he3⟩ := divideLimb 0#64 (high hi) d hd hb hd (high_lt hi)
  rw [append_zero] at hq3 hr3 he3
  simp only [show (0#64 : Word).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add] at he3
  have ⟨hq2, hr2, he2⟩ := divideLimb (remainder w3 dw) (low hi) d hd hb hr3 (low_lt hi)
  have ⟨hq1, hr1, he1⟩ := divideLimb (remainder w2 dw) (high lo) d hd hb hr2 (high_lt lo)
  have ⟨hq0, hr0, he0⟩ := divideLimb (remainder w1 dw) (low lo) d hd hb hr1 (low_lt lo)
  change d * q w3 + r w3 = (high hi).toNat at he3
  change d * q w2 + r w2 = r w3 * limbBase + (low hi).toNat at he2
  change d * q w1 + r w1 = r w2 * limbBase + (high lo).toNat at he1
  change d * q w0 + r w0 = r w1 * limbBase + (low lo).toNat at he0
  change r w0 < d at hr0
  change r w0 = _ % d ∧
    (appendLimb (rv64_divu w3 dw) (rv64_divu w2 dw) ||| (rv64_divu w1 dw >>> 32)).toNat * 2 ^ 64 +
      (appendLimb (rv64_divu w1 dw) (rv64_divu w0 dw)).toNat = _ / d
  have hz : rv64_divu w1 dw >>> 32 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_high, Nat.div_eq_of_lt hq1]
    rfl
  rw [hz, BitVec.or_zero, toNat_appendLimb _ _ hq3 hq2, toNat_appendLimb _ _ hq1 hq0]
  let quotient := (q w3 * limbBase + q w2) * 2 ^ 64 + (q w1 * limbBase + q w0)
  have source (w : Word) : (high w).toNat * limbBase + (low w).toNat = w.toNat := by
    rw [toNat_high, toNat_low, Nat.mul_comm, Nat.div_add_mod]
  have reconstruct : d * quotient + r w0 = hi.toNat * 2 ^ 64 + lo.toNat := by
    rw [← source hi, ← source lo]
    dsimp only [quotient]
    change d * ((q w3 * 2 ^ 32 + q w2) * 2 ^ 64 + (q w1 * 2 ^ 32 + q w0)) + r w0 =
      ((high hi).toNat * 2 ^ 32 + (low hi).toNat) * 2 ^ 64 +
        ((high lo).toNat * 2 ^ 32 + (low lo).toNat)
    norm_num [limbBase] at he3 he2 he1 he0 ⊢
    linarith only [he3, he2, he1, he0]
  change r w0 = _ % d ∧ quotient = _ / d
  rw [← reconstruct, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr0,
    Nat.mul_add_div hd, Nat.div_eq_of_lt hr0, Nat.add_zero]
  exact ⟨rfl, rfl⟩

theorem low_shifts (w : Word) : (w <<< 32) >>> 32 = low w := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat _ _ (by decide), toNat_low]

theorem appendLimb_shift (carry digit : Word) :
    appendLimb carry digit <<< 32 = digit <<< 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hk : 32 ≤ i
  · have hlt : i - 32 < 32 := by omega
    simp [appendLimb, hi, hlt]
  · simp [BitVec.getLsbD_shiftLeft, Nat.lt_of_not_ge hk]

theorem low_shift (w : Word) : low w <<< 32 = w <<< 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_low, limbBase]
  omega

/-- Only the low limb of the subtraction survives the next left shift. -/
theorem sub_shift_congr (x y v : Word) (h : x <<< 32 = y <<< 32) :
    (x - v) <<< 32 = (y - v) <<< 32 := by
  have shiftMod (n : Nat) : n * 2 ^ 32 % 2 ^ 64 = n % 2 ^ 32 * 2 ^ 32 :=
    Nat.mul_mod_mul_right (2 ^ 32) n (2 ^ 32)
  have he := congrArg BitVec.toNat h
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, shiftMod] at he
  have hm : x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32 := by omega
  apply BitVec.eq_of_toNat_eq
  have hdvd : 2 ^ 32 ∣ (2 ^ 64 : Nat) := by decide
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, shiftMod, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ hdvd]
  rw [Nat.add_mod (2 ^ 64 - v.toNat) x.toNat (2 ^ 32),
    Nat.add_mod (2 ^ 64 - v.toNat) y.toNat (2 ^ 32), hm]

/-- The stored remainder needs only the low limb of the last subtraction. -/
theorem sub_truncate_congr (x y v : Word) (h : x <<< 32 = y <<< 32) :
    (x - v).truncate 32 = (y - v).truncate 32 := by
  have he := congrArg (fun w : Word => w >>> (32 : Nat)) (sub_shift_congr x y v h)
  rw [low_shifts, low_shifts] at he
  have eq := congrArg BitVec.toNat he
  rw [toNat_low, toNat_low] at eq
  exact BitVec.eq_of_toNat_eq eq

end ShrincsGolfCandidate.F139_2846.Machine.SignDivide
