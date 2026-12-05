import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.SchemeCodec
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.Machine.UnrankWots

/-!
# Wave 9B Tier 1B RV64IM MitM WOTS Unranker & `check_hwots_carry` (`UnrankWots.lean`)

Verified relocatable RV64IM specifications shared identically between `signImage` and `verifyImage`:
1. `checkHwotsCarry_spec`: `check_hwots_carry` (`51` words, `≤ 62` cyc ok / `≤ 48` cyc fail, zero writes),
   matching `Codebook.decodeHWotsCarry`.
2. `WotsDpTableAt` & `wotsBuildDp_spec`: `wots_build_dp` (`136` words, `g = 0/1`),
   populating `dp0[0..H]` and symmetric half-`pref[0..V/2+1]` (`≤ 64,000` cycles combined).
3. `divmod128_64_spec`: 64-step restoring division (`15` words, `hi < d < 2^63`).
4. `unrankHalf0_spec` & `unrankHalf1_spec`: lexicographic MitM half unrankers with tight `≤ s + k`
   inner-iteration bound.
5. `wotsUnrank_spec`: `wots_unrank` (`178` words), writing `Codebook.unrankWots l rank` to
   `ADDR_DIGITS[0..htL l)` and returning `a0 = step1Idx l (unrankWots l rank)` (`≤ 5,500` cycles/layer).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.UnrankWotsV

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open scoped BigOperators

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 0: Shared 64-bit / 128-bit Arithmetic & BitVec Helpers
    ============================================================================ -/

private theorem bv_ult_eq (a b : Word) : BitVec.ult a b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

private theorem bv0_toNat : (0#64 : Word).toNat = 0 := by
  rw [BitVec.toNat_ofNat, Nat.zero_mod]

private theorem bv1_toNat : (1#64 : Word).toNat = 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_pow (by decide : 64 ≠ 0) (by decide : 1 < 2))]

private theorem rv64_divu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n / d) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1; simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self n d) hn)]

private theorem rv64_remu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n % d) := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1; simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt n hd0) hd)]

private theorem rv64_mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu; dsimp only
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans a.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))),
      Nat.mod_eq_of_lt (lt_trans b.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)))]
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by
    have ha := a.isLt; have hb := b.isLt
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := (pow_add 2 64 64).symm
  rw [Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64)]

private theorem rv64_mulhu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 ((a * b) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]
  have hq : a * b / 2 ^ 64 < 2 ^ 64 := by
    have : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    omega
  rw [bv_ofNat_toNat_of_lt hq]

private theorem bv_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

/-- Exact 128-bit addition with carry: `(a0 + a1 * 2^64) + (b0 + b1 * 2^64) < 2^128`. -/
private theorem add128_eq {a0 a1 b0 b1 : Word}
    (hsum : a0.toNat + b0.toNat + (a1.toNat + b1.toNat) * 2 ^ 64 < 2 ^ 128) :
    let lo := a0 + b0
    let c : Word := if BitVec.ult lo b0 then 1#64 else 0#64
    let hi := a1 + b1 + c
    lo.toNat + hi.toNat * 2 ^ 64 = (a0.toNat + a1.toNat * 2 ^ 64) + (b0.toNat + b1.toNat * 2 ^ 64) := by
  dsimp only
  have ha0 := a0.isLt; have hb0 := b0.isLt; have ha1 := a1.isLt; have hb1 := b1.isLt
  have hlo : (a0 + b0).toNat = (a0.toNat + b0.toNat) % 2 ^ 64 := BitVec.toNat_add a0 b0
  by_cases hc : a0.toNat + b0.toNat < 2 ^ 64
  · have hlo' : (a0 + b0).toNat = a0.toNat + b0.toNat := by rw [hlo, Nat.mod_eq_of_lt hc]
    have hult : BitVec.ult (a0 + b0) b0 = false := by rw [bv_ult_eq, hlo']; exact decide_eq_false (by omega)
    rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hhi : (a1 + b1).toNat = a1.toNat + b1.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [hlo', hhi]; omega
  · have hlo' : (a0 + b0).toNat = a0.toNat + b0.toNat - 2 ^ 64 := by
      rw [hlo]; omega
    have hult : BitVec.ult (a0 + b0) b0 = true := by rw [bv_ult_eq, hlo']; exact decide_eq_true (by omega)
    rw [hult]; simp only [↓reduceIte]
    have hhi : (a1 + b1 + 1#64).toNat = a1.toNat + b1.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_add]
      have h1 : (1#64 : Word).toNat = 1 := bv1_toNat
      rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hlo', hhi]; omega

/-- Exact 128-bit addition on `BitVec.ofNat` limb pairs when `a + b < 2^128`. -/
private theorem add128_ofNat_eq {a b : Nat} (hlt : a + b < 2 ^ 128) :
    BitVec.ofNat 64 (a % 2 ^ 64) + BitVec.ofNat 64 (b % 2 ^ 64) =
      BitVec.ofNat 64 ((a + b) % 2 ^ 64) ∧
    BitVec.ofNat 64 (a / 2 ^ 64) + BitVec.ofNat 64 (b / 2 ^ 64) +
      (if BitVec.ult (BitVec.ofNat 64 (a % 2 ^ 64) + BitVec.ofNat 64 (b % 2 ^ 64))
          (BitVec.ofNat 64 (b % 2 ^ 64)) then 1#64 else 0#64) =
      BitVec.ofNat 64 ((a + b) / 2 ^ 64) := by
  have ha0 : (BitVec.ofNat 64 (a % 2 ^ 64)).toNat = a % 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_mod]
  have hb0 : (BitVec.ofNat 64 (b % 2 ^ 64)).toNat = b % 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_mod]
  have ha1 : (BitVec.ofNat 64 (a / 2 ^ 64)).toNat = a / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; have : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := (pow_add 2 64 64).symm; omega
  have hb1 : (BitVec.ofNat 64 (b / 2 ^ 64)).toNat = b / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; have : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := (pow_add 2 64 64).symm; omega
  have hsum := add128_eq (a0 := BitVec.ofNat 64 (a % 2 ^ 64)) (a1 := BitVec.ofNat 64 (a / 2 ^ 64))
    (b0 := BitVec.ofNat 64 (b % 2 ^ 64)) (b1 := BitVec.ofNat 64 (b / 2 ^ 64)) (by
      rw [ha0, ha1, hb0, hb1]
      have hda := Nat.div_add_mod a (2 ^ 64)
      have hdb := Nat.div_add_mod b (2 ^ 64)
      rw [Nat.mul_comm (2 ^ 64)] at hda hdb; omega)
  dsimp only at hsum
  have hrhs : (BitVec.ofNat 64 (a % 2 ^ 64)).toNat + (BitVec.ofNat 64 (a / 2 ^ 64)).toNat * 2 ^ 64 +
      ((BitVec.ofNat 64 (b % 2 ^ 64)).toNat + (BitVec.ofNat 64 (b / 2 ^ 64)).toNat * 2 ^ 64) = a + b := by
    rw [ha0, ha1, hb0, hb1]
    have hda := Nat.div_add_mod a (2 ^ 64)
    have hdb := Nat.div_add_mod b (2 ^ 64)
    rw [Nat.mul_comm (2 ^ 64)] at hda hdb; omega
  rw [hrhs] at hsum
  have hlo_lt := (BitVec.ofNat 64 (a % 2 ^ 64) + BitVec.ofNat 64 (b % 2 ^ 64)).isLt
  have h2_128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := (pow_add 2 64 64).symm
  have hdab := Nat.div_add_mod (a + b) (2 ^ 64)
  rw [Nat.mul_comm (2 ^ 64)] at hdab
  have hmab := Nat.mod_lt (a + b) (pow_pos (by decide : 0 < 2) 64)
  have hdiv_lt : (a + b) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← h2_128]; exact hlt)
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_mod]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt]; omega

/-- Exact 128-bit subtraction with borrow when `(a0, a1) ≥ (b0, b1)`. -/
private theorem sub128_eq {a0 a1 b0 b1 : Word}
    (hge : b0.toNat + b1.toNat * 2 ^ 64 ≤ a0.toNat + a1.toNat * 2 ^ 64) :
    let borrow : Word := if BitVec.ult a0 b0 then 1#64 else 0#64
    let lo := a0 - b0
    let hi := a1 - b1 - borrow
    lo.toNat + hi.toNat * 2 ^ 64 = (a0.toNat + a1.toNat * 2 ^ 64) - (b0.toNat + b1.toNat * 2 ^ 64) := by
  dsimp only
  have ha0 := a0.isLt; have hb0 := b0.isLt; have ha1 := a1.isLt; have hb1 := b1.isLt
  by_cases hlt : a0.toNat < b0.toNat
  · have hult : BitVec.ult a0 b0 = true := by rw [bv_ult_eq]; simp [hlt]
    rw [hult]; simp only [↓reduceIte]
    have hlo : (a0 - b0).toNat = 2 ^ 64 + a0.toNat - b0.toNat := by
      rw [BitVec.toNat_sub]; omega
    have hhi1 : (a1 - b1).toNat = a1.toNat - b1.toNat := by
      rw [BitVec.toNat_sub]; omega
    have hhi : (a1 - b1 - 1#64).toNat = a1.toNat - b1.toNat - 1 := by
      rw [BitVec.toNat_sub, hhi1]; have : (1#64 : Word).toNat = 1 := bv1_toNat; rw [this]; omega
    rw [hlo, hhi]; omega
  · have hult : BitVec.ult a0 b0 = false := by rw [bv_ult_eq]; simp [hlt]
    rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
    have hlo : (a0 - b0).toNat = a0.toNat - b0.toNat := by
      rw [BitVec.toNat_sub]; omega
    have hhi : (a1 - b1).toNat = a1.toNat - b1.toNat := by
      rw [BitVec.toNat_sub]; omega
    rw [hlo, hhi]; omega

/-- Cancel a common addend modulo `2^128` (instant, no `omega` on `% 2^128`). -/
private theorem mod_add_right_cancel {M u v p : Nat} (hM : 0 < M)
    (hu : u < M) (hv : v < M) (h : (u + p) % M = (v + p) % M) : u = v := by
  have h1 : (u + p) % M = (u + p % M) % M := by rw [Nat.add_mod_mod]
  have h2 : (v + p) % M = (v + p % M) % M := by rw [Nat.add_mod_mod]
  rw [h1, h2] at h
  have hp : p % M < M := Nat.mod_lt p hM
  have hu1 : u + p % M < 2 * M := by omega
  have hv1 : v + p % M < 2 * M := by omega
  by_cases hA : u + p % M < M <;> by_cases hB : v + p % M < M
  · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h; omega
  · have hBm : (v + p % M) % M = v + p % M - M := by
      have := Nat.mod_eq_sub_mod (by omega : M ≤ v + p % M)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hA, hBm] at h; omega
  · have hAm : (u + p % M) % M = u + p % M - M := by
      have := Nat.mod_eq_sub_mod (by omega : M ≤ u + p % M)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hAm, Nat.mod_eq_of_lt hB] at h; omega
  · have hAm : (u + p % M) % M = u + p % M - M := by
      have := Nat.mod_eq_sub_mod (by omega : M ≤ u + p % M)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hBm : (v + p % M) % M = v + p % M - M := by
      have := Nat.mod_eq_sub_mod (by omega : M ≤ v + p % M)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hAm, hBm] at h; omega

/-- 128-bit modular `x - p + N` recovers `r < 2^128` whenever `A + N ≡ P + r (mod 2^128)`. -/
private theorem sub128_add128_eq {a0 a1 p0 p1 n0 n1 : Word}
    (r : Nat) (hr : r < 2 ^ 128)
    (hmod : (a0.toNat + a1.toNat * 2 ^ 64 + (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 =
            (p0.toNat + p1.toNat * 2 ^ 64 + r) % 2 ^ 128) :
    let b1 : Word := if BitVec.ult a0 p0 then 1#64 else 0#64
    let d0 := a0 - p0
    let d1 := a1 - p1 - b1
    let r0 := d0 + n0
    let c2 : Word := if BitVec.ult r0 n0 then 1#64 else 0#64
    let r1 := d1 + n1 + c2
    r0.toNat + r1.toNat * 2 ^ 64 = r := by
  dsimp only
  have ha0 := a0.isLt; have ha1 := a1.isLt
  have hp0 := p0.isLt; have hp1 := p1.isLt
  have hn0 := n0.isLt; have hn1 := n1.isLt
  have hmul_mod : ∀ u v : Nat, (u + v % 2 ^ 64 * 2 ^ 64) % 2 ^ 128 = (u + v * 2 ^ 64) % 2 ^ 128 := by
    intro u v
    have hdiv : v = v % 2 ^ 64 + v / 2 ^ 64 * 2 ^ 64 := (Nat.mod_add_div' v (2 ^ 64)).symm
    conv_rhs => rw [hdiv, Nat.add_mul, Nat.mul_assoc, show 2 ^ 64 * 2 ^ 64 = 2 ^ 128 from (pow_add 2 64 64).symm,
                    ← Nat.add_assoc, Nat.add_mul_mod_self_right]
  set d0 := a0 - p0
  set d1 := a1 - p1 - (if BitVec.ult a0 p0 then 1#64 else 0#64)
  have hd0 := d0.isLt; have hd1 := d1.isLt
  have hd_mod : (d0.toNat + d1.toNat * 2 ^ 64 + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 =
      (a0.toNat + a1.toNat * 2 ^ 64) % 2 ^ 128 := by
    dsimp only [d0, d1]
    by_cases hlt : a0.toNat < p0.toNat
    · have hult : BitVec.ult a0 p0 = true := by rw [bv_ult_eq]; simp [hlt]
      rw [hult]; simp only [↓reduceIte]
      have h1 : (a0 - p0).toNat = 2 ^ 64 + a0.toNat - p0.toNat := by rw [BitVec.toNat_sub]; omega
      have h2 : (a1 - p1 - 1#64).toNat = (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub]; have : (1#64 : Word).toNat = 1 := bv1_toNat; rw [this]; omega
      rw [h1, h2]
      have h3 : 2 ^ 64 + a0.toNat - p0.toNat + (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 * 2 ^ 64 +
          (p0.toNat + p1.toNat * 2 ^ 64) =
          (2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64)) +
          (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 * 2 ^ 64 := by ring
      rw [h3, hmul_mod]
      have h4 : 2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
          (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) * 2 ^ 64 =
          a0.toNat + a1.toNat * 2 ^ 64 + 2 * 2 ^ 128 := by
        have hx1 : 2 ^ 64 + a0.toNat - p0.toNat + p0.toNat = a0.toNat + 2 ^ 64 := by omega
        have hx2 : 2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1 + p1.toNat = a1.toNat + (2 * 2 ^ 64 - 1) := by omega
        have hstep : 2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
            (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) * 2 ^ 64 =
            (2 ^ 64 + a0.toNat - p0.toNat + p0.toNat) +
            (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1 + p1.toNat) * 2 ^ 64 := by ring
        rw [hstep, hx1, hx2, show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 from (pow_add 2 64 64).symm]; ring
      rw [h4, Nat.add_mul_mod_self_right]
    · have hult : BitVec.ult a0 p0 = false := by rw [bv_ult_eq]; simp [hlt]
      rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
      have h1 : (a0 - p0).toNat = a0.toNat - p0.toNat := by rw [BitVec.toNat_sub]; omega
      have h2 : (a1 - p1).toNat = (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 := by rw [BitVec.toNat_sub]; omega
      rw [h1, h2]
      have h3 : a0.toNat - p0.toNat + (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 * 2 ^ 64 +
          (p0.toNat + p1.toNat * 2 ^ 64) =
          (a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64)) +
          (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 * 2 ^ 64 := by ring
      rw [h3, hmul_mod]
      have h4 : a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
          (2 ^ 64 + a1.toNat - p1.toNat) * 2 ^ 64 =
          a0.toNat + a1.toNat * 2 ^ 64 + 1 * 2 ^ 128 := by
        have hx1 : a0.toNat - p0.toNat + p0.toNat = a0.toNat := by omega
        have hx2 : 2 ^ 64 + a1.toNat - p1.toNat + p1.toNat = a1.toNat + 2 ^ 64 := by omega
        have hstep : a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
            (2 ^ 64 + a1.toNat - p1.toNat) * 2 ^ 64 =
            (a0.toNat - p0.toNat + p0.toNat) + (2 ^ 64 + a1.toNat - p1.toNat + p1.toNat) * 2 ^ 64 := by ring
        rw [hstep, hx1, hx2, show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 from (pow_add 2 64 64).symm]; ring
      rw [h4, Nat.add_mul_mod_self_right]
  set r0 := d0 + n0
  set r1 := d1 + n1 + (if BitVec.ult r0 n0 then 1#64 else 0#64)
  have hr_mod : (r0.toNat + r1.toNat * 2 ^ 64) % 2 ^ 128 =
      (d0.toNat + d1.toNat * 2 ^ 64 + (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 := by
    dsimp only [r0, r1]
    have hlo : (d0 + n0).toNat = (d0.toNat + n0.toNat) % 2 ^ 64 := BitVec.toNat_add d0 n0
    by_cases hc : d0.toNat + n0.toNat < 2 ^ 64
    · have hlo' : (d0 + n0).toNat = d0.toNat + n0.toNat := by rw [hlo, Nat.mod_eq_of_lt hc]
      have hult : BitVec.ult (d0 + n0) n0 = false := by rw [bv_ult_eq, hlo']; exact decide_eq_false (by omega)
      rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      rw [hlo', BitVec.toNat_add, hmul_mod]
      congr 1; ring
    · have hlo' : (d0 + n0).toNat = d0.toNat + n0.toNat - 2 ^ 64 := by rw [hlo]; omega
      have hult : BitVec.ult (d0 + n0) n0 = true := by rw [bv_ult_eq, hlo']; exact decide_eq_true (by omega)
      rw [hult]; simp only [↓reduceIte]
      have hhi : (d1 + n1 + 1#64).toNat = (d1.toNat + n1.toNat + 1) % 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_add]; have : (1#64 : Word).toNat = 1 := bv1_toNat; rw [this, Nat.mod_add_mod]
      rw [hlo', hhi, hmul_mod]
      apply congrArg (· % 2 ^ 128)
      have h2 : (d1.toNat + n1.toNat + 1) * 2 ^ 64 = (d1.toNat + n1.toNat) * 2 ^ 64 + 2 ^ 64 := by rw [Nat.add_mul, Nat.one_mul]
      rw [h2]; have h3 : d0.toNat + n0.toNat - 2 ^ 64 + ((d1.toNat + n1.toNat) * 2 ^ 64 + 2 ^ 64) = (d0.toNat + n0.toNat - 2 ^ 64 + 2 ^ 64) + (d1.toNat + n1.toNat) * 2 ^ 64 := by ring
      rw [h3, Nat.sub_add_cancel (by omega : 2 ^ 64 ≤ d0.toNat + n0.toNat)]; ring
  have hr_lt : r0.toNat + r1.toNat * 2 ^ 64 < 2 ^ 128 := by
    have h1 := r0.isLt; have h2 := r1.isLt
    have h3 : r0.toNat + r1.toNat * 2 ^ 64 < (r1.toNat + 1) * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h3 (le_trans (Nat.mul_le_mul_right _ h2) (le_of_eq (pow_add 2 64 64).symm))
  apply mod_add_right_cancel (M := 2 ^ 128) (p := p0.toNat + p1.toNat * 2 ^ 64) (pow_pos (by decide : 0 < 2) 128) hr_lt hr
  calc (r0.toNat + r1.toNat * 2 ^ 64 + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128
      = ((r0.toNat + r1.toNat * 2 ^ 64) % 2 ^ 128 + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 := by
          exact (Nat.mod_add_mod _ _ _).symm
    _ = ((d0.toNat + d1.toNat * 2 ^ 64 + (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 +
          (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 := by rw [hr_mod]
    _ = (d0.toNat + d1.toNat * 2 ^ 64 + (p0.toNat + p1.toNat * 2 ^ 64) +
          (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 := by
          rw [Nat.mod_add_mod]; congr 1; ring
    _ = ((d0.toNat + d1.toNat * 2 ^ 64 + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 +
          (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 := by
          exact (Nat.mod_add_mod _ _ _).symm
    _ = ((a0.toNat + a1.toNat * 2 ^ 64) % 2 ^ 128 + (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 := by rw [hd_mod]
    _ = (a0.toNat + a1.toNat * 2 ^ 64 + (n0.toNat + n1.toNat * 2 ^ 64)) % 2 ^ 128 :=
          Nat.mod_add_mod _ _ _
    _ = (p0.toNat + p1.toNat * 2 ^ 64 + r) % 2 ^ 128 := hmod
    _ = (r + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 := by congr 1; ring


/-- Direct 128-bit modular subtraction identity `(a - p) mod 2^128 = r` (for `chc_ge`). -/
private theorem sub128_mod_eq {a0 a1 p0 p1 : Word} (r : Nat) (hr : r < 2 ^ 128)
    (hmod : (a0.toNat + a1.toNat * 2 ^ 64) % 2 ^ 128 = (p0.toNat + p1.toNat * 2 ^ 64 + r) % 2 ^ 128) :
    (a0 - p0).toNat + (a1 - p1 - (if BitVec.ult a0 p0 then 1#64 else 0#64)).toNat * 2 ^ 64 = r := by
  have h2_128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := (pow_add 2 64 64).symm
  have hmul_mod : ∀ u v : Nat, (u + v % 2 ^ 64 * 2 ^ 64) % 2 ^ 128 = (u + v * 2 ^ 64) % 2 ^ 128 := by
    intro u v
    have hdiv := Nat.div_add_mod v (2 ^ 64)
    have h1 : u + v * 2 ^ 64 = u + v % 2 ^ 64 * 2 ^ 64 + (v / 2 ^ 64) * 2 ^ 128 := by
      calc u + v * 2 ^ 64
          = u + (2 ^ 64 * (v / 2 ^ 64) + v % 2 ^ 64) * 2 ^ 64 := by rw [hdiv]
        _ = u + v % 2 ^ 64 * 2 ^ 64 + (v / 2 ^ 64) * (2 ^ 64 * 2 ^ 64) := by ring
        _ = u + v % 2 ^ 64 * 2 ^ 64 + (v / 2 ^ 64) * 2 ^ 128 := by rw [h2_128]
    rw [h1, Nat.add_mul_mod_self_right]
  set d0 := a0 - p0
  set d1 := a1 - p1 - (if BitVec.ult a0 p0 then 1#64 else 0#64)
  have hd_lt : d0.toNat + d1.toNat * 2 ^ 64 < 2 ^ 128 := by
    have h1 := d0.isLt; have h2 := d1.isLt
    have h3 : d0.toNat + d1.toNat * 2 ^ 64 < (d1.toNat + 1) * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h3 (le_trans (Nat.mul_le_mul_right _ h2) (le_of_eq h2_128.symm))
  have hd_mod : (d0.toNat + d1.toNat * 2 ^ 64 + (p0.toNat + p1.toNat * 2 ^ 64)) % 2 ^ 128 =
      (a0.toNat + a1.toNat * 2 ^ 64) % 2 ^ 128 := by
    dsimp only [d0, d1]
    by_cases hlt : a0.toNat < p0.toNat
    · have hult : BitVec.ult a0 p0 = true := by rw [bv_ult_eq]; simp [hlt]
      rw [hult]; simp only [↓reduceIte]
      have h1 : (a0 - p0).toNat = 2 ^ 64 + a0.toNat - p0.toNat := by rw [BitVec.toNat_sub]; omega
      have h2 : (a1 - p1 - 1#64).toNat = (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub, bv1_toNat]; omega
      rw [h1, h2]
      have h3 : 2 ^ 64 + a0.toNat - p0.toNat + (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 * 2 ^ 64 +
          (p0.toNat + p1.toNat * 2 ^ 64) =
          (2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64)) +
          (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) % 2 ^ 64 * 2 ^ 64 := by ring
      rw [h3, hmul_mod]
      have h4 : 2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
          (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) * 2 ^ 64 =
          a0.toNat + a1.toNat * 2 ^ 64 + 2 * 2 ^ 128 := by
        have hx1 : 2 ^ 64 + a0.toNat - p0.toNat + p0.toNat = a0.toNat + 2 ^ 64 := by omega
        have hx2 : 2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1 + p1.toNat = a1.toNat + (2 * 2 ^ 64 - 1) := by omega
        have hstep : 2 ^ 64 + a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
            (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1) * 2 ^ 64 =
            (2 ^ 64 + a0.toNat - p0.toNat + p0.toNat) +
            (2 ^ 64 + 2 ^ 64 + a1.toNat - p1.toNat - 1 + p1.toNat) * 2 ^ 64 := by ring
        rw [hstep, hx1, hx2, show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 from (pow_add 2 64 64).symm]; ring
      rw [h4, Nat.add_mul_mod_self_right]
    · have hult : BitVec.ult a0 p0 = false := by rw [bv_ult_eq]; simp [hlt]
      rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
      have h1 : (a0 - p0).toNat = a0.toNat - p0.toNat := by rw [BitVec.toNat_sub]; omega
      have h2 : (a1 - p1).toNat = (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 := by rw [BitVec.toNat_sub]; omega
      rw [h1, h2]
      have h3 : a0.toNat - p0.toNat + (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 * 2 ^ 64 +
          (p0.toNat + p1.toNat * 2 ^ 64) =
          (a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64)) +
          (2 ^ 64 + a1.toNat - p1.toNat) % 2 ^ 64 * 2 ^ 64 := by ring
      rw [h3, hmul_mod]
      have h4 : a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
          (2 ^ 64 + a1.toNat - p1.toNat) * 2 ^ 64 =
          a0.toNat + a1.toNat * 2 ^ 64 + 1 * 2 ^ 128 := by
        have hx1 : a0.toNat - p0.toNat + p0.toNat = a0.toNat := by omega
        have hx2 : 2 ^ 64 + a1.toNat - p1.toNat + p1.toNat = a1.toNat + 2 ^ 64 := by omega
        have hstep : a0.toNat - p0.toNat + (p0.toNat + p1.toNat * 2 ^ 64) +
            (2 ^ 64 + a1.toNat - p1.toNat) * 2 ^ 64 =
            (a0.toNat - p0.toNat + p0.toNat) + (2 ^ 64 + a1.toNat - p1.toNat + p1.toNat) * 2 ^ 64 := by ring
        rw [hstep, hx1, hx2, show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 from (pow_add 2 64 64).symm]; ring
      rw [h4, Nat.add_mul_mod_self_right]
  apply mod_add_right_cancel (M := 2 ^ 128) (p := p0.toNat + p1.toNat * 2 ^ 64) (pow_pos (by decide : 0 < 2) 128) hd_lt hr
  rw [hd_mod, hmod, Nat.add_comm r]

/-! ============================================================================
    SECTION 1: `check_hwots_carry` (`51` words, `≤ 62` cyc ok / `≤ 48` cyc fail)
    ============================================================================ -/

private def chcBlk0    : List (BitVec 32) := (checkHwotsCarryCodeV.drop 0).take 8
private def chcBlk1    : List (BitVec 32) := (checkHwotsCarryCodeV.drop 9).take 7
private def chcBlk2    : List (BitVec 32) := (checkHwotsCarryCodeV.drop 16).take 9
private def chcBlkC25  : List (BitVec 32) := (checkHwotsCarryCodeV.drop 25).take 1
private def chcBlkC26  : List (BitVec 32) := (checkHwotsCarryCodeV.drop 26).take 1
private def chcBlkC27  : List (BitVec 32) := (checkHwotsCarryCodeV.drop 27).take 1
private def chcBlkC28  : List (BitVec 32) := (checkHwotsCarryCodeV.drop 28).take 1
private def chcBlkC29  : List (BitVec 32) := (checkHwotsCarryCodeV.drop 29).take 1
private def chcBlkSub1 : List (BitVec 32) := (checkHwotsCarryCodeV.drop 30).take 10
private def chcBlkGe0  : List (BitVec 32) := (checkHwotsCarryCodeV.drop 40).take 1
private def chcBlkGe1  : List (BitVec 32) := (checkHwotsCarryCodeV.drop 41).take 4
private def chcBlkOk   : List (BitVec 32) := (checkHwotsCarryCodeV.drop 45).take 3
private def chcBlkFail : List (BitVec 32) := (checkHwotsCarryCodeV.drop 49).take 1

shrincs_block chcSym0    := symRun {} chcBlk0 0x1000#64 12
shrincs_block chcSym1    := symRun {} chcBlk1 0x1000#64 12
shrincs_block chcSym2    := symRun {} chcBlk2 0x1000#64 16
shrincs_block chcSymC25  := symRun {} chcBlkC25 0x1000#64 4
shrincs_block chcSymC26  := symRun {} chcBlkC26 0x1000#64 4
shrincs_block chcSymC27  := symRun {} chcBlkC27 0x1000#64 4
shrincs_block chcSymC28  := symRun {} chcBlkC28 0x1000#64 4
shrincs_block chcSymC29  := symRun {} chcBlkC29 0x1000#64 4
shrincs_block chcSymSub1 := symRun {} chcBlkSub1 0x1000#64 16
shrincs_block chcSymGe0  := symRun {} chcBlkGe0 0x1000#64 4
shrincs_block chcSymGe1  := symRun {} chcBlkGe1 0x1000#64 8
shrincs_block chcSymOk   := symRun {} chcBlkOk 0x1000#64 6
shrincs_block chcSymFail := symRun {} chcBlkFail 0x1000#64 4

private theorem chcIndep0    : allPcIndep chcBlk0 = true := rfl
private theorem chcIndep1    : allPcIndep chcBlk1 = true := rfl
private theorem chcIndep2    : allPcIndep chcBlk2 = true := rfl
private theorem chcIndepC25  : allPcIndep chcBlkC25 = true := rfl
private theorem chcIndepC26  : allPcIndep chcBlkC26 = true := rfl
private theorem chcIndepC27  : allPcIndep chcBlkC27 = true := rfl
private theorem chcIndepC28  : allPcIndep chcBlkC28 = true := rfl
private theorem chcIndepC29  : allPcIndep chcBlkC29 = true := rfl
private theorem chcIndepSub1 : allPcIndep chcBlkSub1 = true := rfl
private theorem chcIndepGe0  : allPcIndep chcBlkGe0 = true := rfl
private theorem chcIndepGe1  : allPcIndep chcBlkGe1 = true := rfl
private theorem chcIndepOk   : allPcIndep chcBlkOk = true := rfl
private theorem chcIndepFail : allPcIndep chcBlkFail = true := rfl

private theorem chcPres0    : regFilePreserved [.x5, .x6, .x14, .x15] chcSym0.res.st.regs = true := rfl
private theorem chcPres1    : regFilePreserved [.x7, .x17, .x28, .x29] chcSym1.res.st.regs = true := rfl
private theorem chcPres2    : regFilePreserved [.x7, .x11, .x13, .x28, .x30, .x31] chcSym2.res.st.regs = true := rfl
private theorem chcPresC25  : regFilePreserved [] chcSymC25.res.st.regs = true := rfl
private theorem chcPresC26  : regFilePreserved [] chcSymC26.res.st.regs = true := rfl
private theorem chcPresC27  : regFilePreserved [] chcSymC27.res.st.regs = true := rfl
private theorem chcPresC28  : regFilePreserved [] chcSymC28.res.st.regs = true := rfl
private theorem chcPresC29  : regFilePreserved [] chcSymC29.res.st.regs = true := rfl
private theorem chcPresSub1 : regFilePreserved [.x7, .x11, .x13, .x17] chcSymSub1.res.st.regs = true := rfl
private theorem chcPresGe0  : regFilePreserved [] chcSymGe0.res.st.regs = true := rfl
private theorem chcPresGe1  : regFilePreserved [.x7, .x11, .x13] chcSymGe1.res.st.regs = true := rfl
private theorem chcPresOk   : regFilePreserved [.x7, .x10, .x12] chcSymOk.res.st.regs = true := rfl
private theorem chcPresFail : regFilePreserved [.x10] chcSymFail.res.st.regs = true := rfl

private theorem chcMemNil0    : chcSym0.res.st.mem = [] := rfl
private theorem chcMemNil1    : chcSym1.res.st.mem = [] := rfl
private theorem chcMemNil2    : chcSym2.res.st.mem = [] := rfl
private theorem chcMemNilC25  : chcSymC25.res.st.mem = [] := rfl
private theorem chcMemNilC26  : chcSymC26.res.st.mem = [] := rfl
private theorem chcMemNilC27  : chcSymC27.res.st.mem = [] := rfl
private theorem chcMemNilC28  : chcSymC28.res.st.mem = [] := rfl
private theorem chcMemNilC29  : chcSymC29.res.st.mem = [] := rfl
private theorem chcMemNilSub1 : chcSymSub1.res.st.mem = [] := rfl
private theorem chcMemNilGe0  : chcSymGe0.res.st.mem = [] := rfl
private theorem chcMemNilGe1  : chcSymGe1.res.st.mem = [] := rfl
private theorem chcMemNilOk   : chcSymOk.res.st.mem = [] := rfl
private theorem chcMemNilFail : chcSymFail.res.st.mem = [] := rfl

private theorem decode_lbu_x16_x6_16 : decodeInstruction 0x01034803#32 = some (.base (.LBU .x16 .x6 16#12)) := rfl

private theorem hWotsX136_decomp (ans : BitVec 256) :
    hWotsX136 ans =
      (ans.extractLsb' 0 64).toNat +
      (ans.extractLsb' 64 64).toNat * 2 ^ 64 +
      (ans.extractLsb' 128 8).toNat * 2 ^ 128 := by
  have h1 : ans.extractLsb' 0 136 =
      BitVec.ofNat 136 ((ans.extractLsb' 0 64).toNat +
        (ans.extractLsb' 64 64).toNat * 2 ^ 64 +
        (ans.extractLsb' 128 8).toNat * 2 ^ 128) := by
    have h0 := (ans.extractLsb' 0 64).isLt
    have hm := (ans.extractLsb' 64 64).isLt
    have h01 : (ans.extractLsb' 0 64).toNat + (ans.extractLsb' 64 64).toNat * 2 ^ 64 < 2 ^ 128 := by omega
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', Nat.zero_add,
        testBit_add_mul_two_pow h01]
    by_cases h128 : i < 128
    · rw [if_pos h128, testBit_add_mul_two_pow h0]
      by_cases h64 : i < 64
      · rw [if_pos h64, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']; simp [hi, h64]
      · rw [if_neg h64, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
        simp [hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
    · rw [if_neg h128, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
      simp [hi, show i - 128 < 8 by omega, show 128 + (i - 128) = i by omega]
  unfold hWotsX136
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := (ans.extractLsb' 0 64).isLt
  have := (ans.extractLsb' 64 64).isLt
  have := (ans.extractLsb' 128 8).isLt
  omega

private theorem hwots_top64_word (ans : BitVec 256) :
    ((((ans.extractLsb' 128 8).zeroExtend 64) <<< ((56#64 : Word).toNat % 64)) |||
      ((ans.extractLsb' 64 64) >>> ((8#64 : Word).toNat % 64))) =
      BitVec.ofNat 64 (hWotsX136 ans / 2 ^ 72) := by
  have hdec := hWotsX136_decomp ans
  have h0 := (ans.extractLsb' 0 64).isLt
  have hm := (ans.extractLsb' 64 64).isLt
  have hh := (ans.extractLsb' 128 8).isLt
  have hdiv : hWotsX136 ans / 2 ^ 72 =
      (ans.extractLsb' 64 64).toNat / 2 ^ 8 + (ans.extractLsb' 128 8).toNat * 2 ^ 56 := by
    rw [hdec]; omega
  have hmid56 : (ans.extractLsb' 64 64).toNat / 2 ^ 8 < 2 ^ 56 := by omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, hdiv, testBit_add_mul_two_pow hmid56]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.testBit_toNat, Nat.testBit_div_two_pow, hi, decide_true, Bool.true_and,
    show (56#64 : Word).toNat % 64 = 56 from rfl,
    show (8#64 : Word).toNat % 64 = 8 from rfl]
  by_cases h56 : i < 56
  · simp [h56, show 8 + i < 64 by omega, show i + 8 = 8 + i by omega]
  · simp [h56, show ¬ (8 + i < 64) by omega, show i - 56 < 8 by omega, show i - 56 < 64 by omega]

private theorem getByte_hout16 (s : MachineState) (ans : BitVec 256)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    s.getByte (ADDR_HOUT + 16#64) = ans.extractLsb' 128 8 := by
  unfold MachineState.getByte
  have hal : alignToDword (ADDR_HOUT + 16#64) = ADDR_HOUT + 16#64 := rfl
  have hbo : byteOffset (ADDR_HOUT + 16#64) = 0 := rfl
  rw [hal, hbo, hm2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [extractByte, BitVec.getLsbD_extractLsb', hi, show i < 64 by omega]

private theorem nHtx_bounds (l : Nat) (hl : l < 4) :
    N_HTX l < 2 ^ 112 ∧
    0 < N_HTX l / 2 ^ 72 ∧
    N_HTX l / 2 ^ 72 < 2 ^ 64 ∧
    WOTS_HIT_K * htCarryT l < N_HTX l / 2 ^ 72 ∧
    WOTS_HIT_K * htCarryT l < 2 ^ 25 ∧
    htCarryT l < 2 ^ 64 := by
  match l, hl with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide

/-- Core 136-bit quotient estimate lemma:
    `q_est = (x / 2^72) / (N / 2^72)` satisfies:
    1. `x / N ≤ q_est` always;
    2. if `x < KH_T * N`, then `q_est ≤ KH_T`;
    3. if `q_est ≤ KH_T`, then `q_est = x / N ∨ q_est = x / N + 1` (and `q_est * N < 2^136`). -/
private theorem q_est_props {l x : Nat} (hl : l < 4) (_hx : x < 2 ^ 136) :
    let N := N_HTX l
    let Ttop := N / 2 ^ 72
    let khT := WOTS_HIT_K * htCarryT l
    let q := x / N
    let qEst := (x / 2 ^ 72) / Ttop
    q ≤ qEst ∧
    (x < khT * N → qEst ≤ khT) ∧
    (qEst ≤ khT → (qEst = q ∨ qEst = q + 1) ∧ qEst * N < 2 ^ 136) := by
  dsimp only
  obtain ⟨hN112, hTpos, _, hkhLtT, hkh25, _⟩ := nHtx_bounds l hl
  have hNpos : 0 < N_HTX l := nHtx_pos l
  have hN_ge : N_HTX l / 2 ^ 72 * 2 ^ 72 ≤ N_HTX l := Nat.div_mul_le_self _ _
  have hN_lt : N_HTX l < (N_HTX l / 2 ^ 72 + 1) * 2 ^ 72 := by
    have h1 := Nat.div_add_mod (N_HTX l) (2 ^ 72)
    have h2 := Nat.mod_lt (N_HTX l) (pow_pos (by decide : 0 < 2) 72)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hq_le : x / N_HTX l ≤ x / 2 ^ 72 / (N_HTX l / 2 ^ 72) := by
    rw [Nat.le_div_iff_mul_le hTpos]
    have h1 : x / N_HTX l * (N_HTX l / 2 ^ 72) * 2 ^ 72 ≤ x := by
      calc x / N_HTX l * (N_HTX l / 2 ^ 72) * 2 ^ 72
          = x / N_HTX l * (N_HTX l / 2 ^ 72 * 2 ^ 72) := Nat.mul_assoc _ _ _
        _ ≤ x / N_HTX l * N_HTX l := Nat.mul_le_mul_left _ hN_ge
        _ ≤ x := Nat.div_mul_le_self _ _
    omega
  refine ⟨hq_le, ?_, ?_⟩
  · intro hxlt
    have hlt_top : x / 2 ^ 72 < (WOTS_HIT_K * htCarryT l + 1) * (N_HTX l / 2 ^ 72) := by
      have h1 : WOTS_HIT_K * htCarryT l * N_HTX l <
          (WOTS_HIT_K * htCarryT l + 1) * (N_HTX l / 2 ^ 72) * 2 ^ 72 := by
        have h2 : WOTS_HIT_K * htCarryT l * N_HTX l <
            WOTS_HIT_K * htCarryT l * ((N_HTX l / 2 ^ 72 + 1) * 2 ^ 72) :=
          Nat.mul_lt_mul_of_pos_left hN_lt (Nat.mul_pos (by decide) (htCarryT_pos l))
        have h3 : WOTS_HIT_K * htCarryT l * 2 ^ 72 < (N_HTX l / 2 ^ 72) * 2 ^ 72 :=
          Nat.mul_lt_mul_of_pos_right hkhLtT (pow_pos (by decide : 0 < 2) 72)
        calc WOTS_HIT_K * htCarryT l * N_HTX l
            < WOTS_HIT_K * htCarryT l * ((N_HTX l / 2 ^ 72 + 1) * 2 ^ 72) := h2
          _ = WOTS_HIT_K * htCarryT l * (N_HTX l / 2 ^ 72) * 2 ^ 72 + WOTS_HIT_K * htCarryT l * 2 ^ 72 := by ring
          _ < WOTS_HIT_K * htCarryT l * (N_HTX l / 2 ^ 72) * 2 ^ 72 + (N_HTX l / 2 ^ 72) * 2 ^ 72 := Nat.add_lt_add_left h3 _
          _ = (WOTS_HIT_K * htCarryT l + 1) * (N_HTX l / 2 ^ 72) * 2 ^ 72 := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul hTpos).mpr hlt_top
    omega
  · intro hle
    set qe := x / 2 ^ 72 / (N_HTX l / 2 ^ 72)
    have hprod_lt : qe * N_HTX l < x + N_HTX l := by
      have h1 : qe * (N_HTX l / 2 ^ 72) * 2 ^ 72 ≤ x := by
        have ha : qe * (N_HTX l / 2 ^ 72) ≤ x / 2 ^ 72 := Nat.div_mul_le_self _ _
        have hb : x / 2 ^ 72 * 2 ^ 72 ≤ x := Nat.div_mul_le_self _ _
        exact le_trans (Nat.mul_le_mul_right _ ha) hb
      have h2 : qe * 2 ^ 72 < N_HTX l := by
        have h3 : qe * 2 ^ 72 ≤ WOTS_HIT_K * htCarryT l * 2 ^ 72 := Nat.mul_le_mul_right _ hle
        have h4 : WOTS_HIT_K * htCarryT l * 2 ^ 72 < N_HTX l / 2 ^ 72 * 2 ^ 72 :=
          Nat.mul_lt_mul_of_pos_right hkhLtT (pow_pos (by decide : 0 < 2) 72)
        exact lt_of_le_of_lt h3 (lt_of_lt_of_le h4 hN_ge)
      have h3 : qe * N_HTX l ≤ qe * ((N_HTX l / 2 ^ 72 + 1) * 2 ^ 72) :=
        Nat.mul_le_mul_left _ (le_of_lt hN_lt)
      have h4 : qe * ((N_HTX l / 2 ^ 72 + 1) * 2 ^ 72) = qe * (N_HTX l / 2 ^ 72) * 2 ^ 72 + qe * 2 ^ 72 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
      exact lt_of_le_of_lt (h4 ▸ h3) (Nat.add_lt_add_of_le_of_lt h1 h2)
    have hqEst_le : qe ≤ x / N_HTX l + 1 := by
      by_contra hgt
      have hge2 : x / N_HTX l + 2 ≤ qe := by omega
      have h1 : (x / N_HTX l + 2) * N_HTX l ≤ qe * N_HTX l := Nat.mul_le_mul_right _ hge2
      have h2 : x < (x / N_HTX l + 1) * N_HTX l := by
        have hd := Nat.div_add_mod x (N_HTX l)
        have hm := Nat.mod_lt x hNpos
        rw [Nat.mul_comm] at hd
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : (x / N_HTX l + 2) * N_HTX l = (x / N_HTX l + 1) * N_HTX l + N_HTX l := by
        rw [show x / N_HTX l + 2 = (x / N_HTX l + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have h136 : x / 2 ^ 72 / (N_HTX l / 2 ^ 72) * N_HTX l < 2 ^ 136 := by
      have hcap := wots_x136_cap l
      have : x / 2 ^ 72 / (N_HTX l / 2 ^ 72) * N_HTX l ≤ WOTS_HIT_K * htCarryT l * N_HTX l :=
        Nat.mul_le_mul_right _ hle
      omega
    exact ⟨by omega, h136⟩

private theorem chc_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base checkHwotsCarryCodeV)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) chcBlkFail)
    (hretFail : checkHwotsCarryCodeV[50]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 49)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc chcSymFail chcIndepFail hsubFail s hpc trivial
  set s2 := chcSymFail.res.st.toState s
    (chcSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 49) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved chcPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil chcMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 50) := by
    simp only [s2, SymState.toState_pc, chcSymFail.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 49)) 4#64
  have hstRet := Steps.of_ret hcode 50 hretFail s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hst.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, chcSymFail.res, RegFile.get, E.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩


private theorem accessValid_htParam (l off : Nat) (hl : l < 4) (hoff : off < 128) (hal : off % 8 = 0) :
    accessValid (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 off) 8 = true := by
  have h : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 off).toNat = 0x2c00 + 128 * l + off := by
    rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 by rfl, bv_ofNat_add, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
  exact accessValid_of_nat _ 8 (by rw [h]; unfold MEMORY_BYTES; omega) (by rw [h]; omega)

private theorem chc_ok_finish {image : Image} {base : Word}
    (hcode : CodeAt image base checkHwotsCarryCodeV)
    (hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) chcBlkOk)
    (hretOk : checkHwotsCarryCodeV[48]? = some 0x00008067#32)
    (l q : Nat) (hl : l < 4) (hq : q < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 45))
    (hx5 : s.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 q)
    (hht : HtParamsTableAt s) :
    ∃ t : MachineState,
      Steps image s 4 7 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 1#64 ∧
      t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x12 = BitVec.ofNat 64 (q % htCarryT l) ∧
      t.getReg .x13 = s.getReg .x13 ∧
      RegsPreserved [.x7, .x10, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hTmem : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 112#64) =
      BitVec.ofNat 64 (htCarryT l) := (hht l hl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hobl : chcSymOk.res.obligs s := by
    simp only [Result.obligs, chcSymOk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5, true_and, and_true]
    exact accessValid_htParam l 112 hl (by decide) (by decide)
  have hst := symRun_reloc chcSymOk chcIndepOk hsubOk s hpc hobl
  set s2 := chcSymOk.res.st.toState s
    (chcSymOk.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
  have hregs2 : RegsPreserved [.x7, .x10, .x12] s s2 := SymState.regsPreserved chcPresOk s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil chcMemNilOk s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 48) := by
    simp only [s2, SymState.toState_pc, chcSymOk.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 45)) 12#64
  have hstRet := Steps.of_ret hcode 48 hretOk s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  have hrem : rv64_remu (BitVec.ofNat 64 q) (BitVec.ofNat 64 (htCarryT l)) =
      BitVec.ofNat 64 (q % htCarryT l) :=
    rv64_remu_ofNat q (htCarryT l) hq (htCarryT_pos l) (nHtx_bounds l hl).2.2.2.2.2
  refine ⟨t, Steps.of_eq (hst.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, chcSymOk.res, RegFile.get, E.eval],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; exact hregs2 .x11 (by decide),
    by dsimp only [t]; rw [MachineState.getReg_setPC]
       simp only [s2, SymState.toState_getReg, chcSymOk.res, RegFile.get, E.eval, BinOp.eval,
         Addr.eval, hx5, hx17, hTmem, hrem],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; exact hregs2 .x13 (by decide),
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

/-- 3-word unsigned comparison `(a4, a5, a6)` vs `(a1, a3, t3)` starting at word 26 (assuming `a6 ≥ t3`). -/
private theorem chc_cmp_tail {image : Image} {base : Word}
    (hsub26 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) chcBlkC26)
    (hsub27 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) chcBlkC27)
    (hsub28 : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) chcBlkC28)
    (hsub29 : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) chcBlkC29)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 26))
    (hge2 : (s.getReg .x28).toNat ≤ (s.getReg .x16).toNat) :
    let x := (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128
    let p := (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128
    ∃ (k : Nat) (t : MachineState),
      k ≤ 4 ∧ Steps image s k k t ∧
      t.pc = (if x < p then base + BitVec.ofNat 64 (4 * 30) else base + BitVec.ofNat 64 (4 * 40)) ∧
      RegsPreserved [] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  dsimp only
  have ha4 := (s.getReg .x14).isLt; have ha5 := (s.getReg .x15).isLt
  have ha1 := (s.getReg .x11).isLt; have ha3 := (s.getReg .x13).isLt
  -- Step 26: bne a6, t3, chc_ge
  have hst26 := symRun_reloc chcSymC26 chcIndepC26 hsub26 s hpc trivial
  set s1 := chcSymC26.res.st.toState s
    (chcSymC26.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hreg1 : RegsPreserved [] s s1 := SymState.regsPreserved chcPresC26 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chcMemNilC26 s _
  by_cases hhi_ne : s.getReg .x16 ≠ s.getReg .x28
  · have hhi_gt : (s.getReg .x28).toNat < (s.getReg .x16).toNat := by
      have : (s.getReg .x16).toNat ≠ (s.getReg .x28).toNat := fun h => hhi_ne (BitVec.eq_of_toNat_eq h)
      omega
    have hnotlt : ¬ ((s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
        (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128) := by omega
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 40) := by
      simp only [s1, SymState.toState_pc, chcSymC26.res, E.eval, BinOp.eval, CmpOp.eval,
        bne_iff_ne.mpr hhi_ne, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 56#64
    exact ⟨1, s1, by decide, hst26, by rw [if_neg hnotlt, hpc1], hreg1, hmem1⟩
  · push Not at hhi_ne
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 27) := by
      simp only [s1, SymState.toState_pc, chcSymC26.res, E.eval, BinOp.eval, CmpOp.eval,
        hhi_ne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 4#64
    -- Step 27: bltu a5, a3, chc_sub1
    have hst27 := symRun_reloc chcSymC27 chcIndepC27 hsub27 s1 hpc1 trivial
    set s2 := chcSymC27.res.st.toState s1
      (chcSymC27.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
    have hreg2 : RegsPreserved [] s s2 :=
      hreg1.trans (SymState.regsPreserved chcPresC27 s1 _) (fun _ h => h) (by simp)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil chcMemNilC27 s1 _ a).trans (hmem1 a)
    have hs1_15 : s1.getReg .x15 = s.getReg .x15 := hreg1 .x15 (by simp)
    have hs1_13 : s1.getReg .x13 = s.getReg .x13 := hreg1 .x13 (by simp)
    by_cases hmid_lt : (s.getReg .x15).toNat < (s.getReg .x13).toNat
    · have hlt : (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
          (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128 := by
        rw [hhi_ne]; omega
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 30) := by
        simp only [s2, SymState.toState_pc, chcSymC27.res, E.eval, BinOp.eval, CmpOp.eval,
          hs1_15, hs1_13, bv_ult_eq, hmid_lt, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 12#64
      exact ⟨2, s2, by decide, hst26.trans hst27, by rw [if_pos hlt, hpc2], hreg2, hmem2⟩
    · have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 28) := by
        simp only [s2, SymState.toState_pc, chcSymC27.res, E.eval, BinOp.eval, CmpOp.eval,
          hs1_15, hs1_13, bv_ult_eq, hmid_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 4#64
      -- Step 28: bne a5, a3, chc_ge
      have hst28 := symRun_reloc chcSymC28 chcIndepC28 hsub28 s2 hpc2 trivial
      set s3 := chcSymC28.res.st.toState s2
        (chcSymC28.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 28) - 0x1000#64))
      have hreg3 : RegsPreserved [] s s3 :=
        hreg2.trans (SymState.regsPreserved chcPresC28 s2 _) (fun _ h => h) (by simp)
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil chcMemNilC28 s2 _ a).trans (hmem2 a)
      have hs2_15 : s2.getReg .x15 = s.getReg .x15 := hreg2 .x15 (by simp)
      have hs2_13 : s2.getReg .x13 = s.getReg .x13 := hreg2 .x13 (by simp)
      by_cases hmid_ne : s.getReg .x15 ≠ s.getReg .x13
      · have hmid_gt : (s.getReg .x13).toNat < (s.getReg .x15).toNat := by
          have : (s.getReg .x15).toNat ≠ (s.getReg .x13).toNat := fun h => hmid_ne (BitVec.eq_of_toNat_eq h)
          omega
        have hnotlt : ¬ ((s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
            (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128) := by
          rw [hhi_ne]; omega
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 40) := by
          simp only [s3, SymState.toState_pc, chcSymC28.res, E.eval, BinOp.eval, CmpOp.eval,
            hs2_15, hs2_13, bne_iff_ne.mpr hmid_ne, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 48#64
        exact ⟨3, s3, by decide, (hst26.trans hst27).trans hst28, by rw [if_neg hnotlt, hpc3], hreg3, hmem3⟩
      · push Not at hmid_ne
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 29) := by
          simp only [s3, SymState.toState_pc, chcSymC28.res, E.eval, BinOp.eval, CmpOp.eval,
            hs2_15, hs2_13, hmid_ne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 4#64
        -- Step 29: bgeu a4, a1, chc_ge
        have hst29 := symRun_reloc chcSymC29 chcIndepC29 hsub29 s3 hpc3 trivial
        set s4 := chcSymC29.res.st.toState s3
          (chcSymC29.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
        have hreg4 : RegsPreserved [] s s4 :=
          hreg3.trans (SymState.regsPreserved chcPresC29 s3 _) (fun _ h => h) (by simp)
        have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
          (SymState.memEq_of_nil chcMemNilC29 s3 _ a).trans (hmem3 a)
        have hs3_14 : s3.getReg .x14 = s.getReg .x14 := hreg3 .x14 (by simp)
        have hs3_11 : s3.getReg .x11 = s.getReg .x11 := hreg3 .x11 (by simp)
        by_cases hlo_lt : (s.getReg .x14).toNat < (s.getReg .x11).toNat
        · have hlt : (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
              (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128 := by
            rw [hhi_ne, hmid_ne]; omega
          have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 30) := by
            simp only [s4, SymState.toState_pc, chcSymC29.res, E.eval, BinOp.eval, CmpOp.eval,
              hs3_14, hs3_11, bv_ult_eq, hlo_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 4#64
          exact ⟨4, s4, by decide, ((hst26.trans hst27).trans hst28).trans hst29,
            by rw [if_pos hlt, hpc4], hreg4, hmem4⟩
        · have hnotlt : ¬ ((s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
              (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128) := by
            rw [hhi_ne, hmid_ne]; omega
          have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 40) := by
            simp only [s4, SymState.toState_pc, chcSymC29.res, E.eval, BinOp.eval, CmpOp.eval,
              hs3_14, hs3_11, bv_ult_eq, hlo_lt, decide_false, Bool.not_false, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 44#64
          exact ⟨4, s4, by decide, ((hst26.trans hst27).trans hst28).trans hst29,
            by rw [if_neg hnotlt, hpc4], hreg4, hmem4⟩


/-- Words 16..24 (`9` steps, `21` cycles): compute exact 136-bit product `(a1, a3, t3) = qEst * N_HTX l`. -/
private theorem chc_mul136 {image : Image} {base : Word}
    (hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) chcBlk2)
    (l qEst : Nat) (hl : l < 4) (hqEst64 : qEst < 2 ^ 64) (hP136 : qEst * N_HTX l < 2 ^ 136)
    (s3 : MachineState) (hpc : s3.pc = base + BitVec.ofNat 64 (4 * 16))
    (hx5 : s3.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hx17 : s3.getReg .x17 = BitVec.ofNat 64 qEst)
    (hht : HtParamsTableAt s3) :
    ∃ s4 : MachineState,
      Steps image s3 9 21 s4 ∧
      s4.pc = base + BitVec.ofNat 64 (4 * 25) ∧
      (s4.getReg .x11).toNat + (s4.getReg .x13).toNat * 2 ^ 64 + (s4.getReg .x28).toNat * 2 ^ 128 = qEst * N_HTX l ∧
      s4.getReg .x30 = BitVec.ofNat 64 (N_HTX l) ∧
      s4.getReg .x31 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
      RegsPreserved [.x7, .x11, .x13, .x28, .x30, .x31] s3 s4 ∧
      (∀ a, s4.getMem a = s3.getMem a) := by
  have hN112 : N_HTX l < 2 ^ 112 := (nHtx_bounds l hl).1
  have hhtl := hht l hl
  have hmem_Nlo : s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64) = BitVec.ofNat 64 (N_HTX l) := hhtl.2.2.2.2.1
  have hmem_Nhi : s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) := hhtl.2.2.2.2.2.1
  have hobl2 : chcSym2.res.obligs s3 := by
    simp only [Result.obligs, chcSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5, true_and, and_true]
    exact ⟨accessValid_htParam l 40 hl (by decide) (by decide),
           accessValid_htParam l 32 hl (by decide) (by decide)⟩
  have hst2 := symRun_reloc chcSym2 chcIndep2 hsub2 s3 hpc hobl2
  set s4 := chcSym2.res.st.toState s3
    (chcSym2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
  have hreg4 : RegsPreserved [.x7, .x11, .x13, .x28, .x30, .x31] s3 s4 :=
    SymState.regsPreserved chcPres2 s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil chcMemNil2 s3 _
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 25) := by
    simp only [s4, SymState.toState_pc, chcSym2.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 36#64
  have hNlo_eq : (BitVec.ofNat 64 (N_HTX l)).toNat = N_HTX l % 2 ^ 64 := BitVec.toNat_ofNat _ _
  have hNhi_eq : (BitVec.ofNat 64 (N_HTX l / 2 ^ 64)).toNat = N_HTX l / 2 ^ 64 :=
    bv_ofNat_toNat_of_lt (by omega)
  have hProd : (s4.getReg .x11).toNat + (s4.getReg .x13).toNat * 2 ^ 64 + (s4.getReg .x28).toNat * 2 ^ 128 =
      qEst * N_HTX l := by
    simp only [s4, SymState.toState_getReg, chcSym2.res, RegFile.get, E.eval, BinOp.eval,
      CmpOp.eval, Addr.eval, hx5, hx17, hmem_Nlo, hmem_Nhi]
    set wQ : Word := BitVec.ofNat 64 qEst
    set wL : Word := BitVec.ofNat 64 (N_HTX l)
    set wH : Word := BitVec.ofNat 64 (N_HTX l / 2 ^ 64)
    have hQ : wQ.toNat = qEst := bv_ofNat_toNat_of_lt hqEst64
    have hL : wL.toNat = N_HTX l % 2 ^ 64 := hNlo_eq
    have hH : wH.toNat = N_HTX l / 2 ^ 64 := hNhi_eq
    have h1 : (wQ * wL).toNat = (qEst * (N_HTX l % 2 ^ 64)) % 2 ^ 64 := by rw [BitVec.toNat_mul, hQ, hL]
    have h2 : (rv64_mulhu wQ wL).toNat = (qEst * (N_HTX l % 2 ^ 64)) / 2 ^ 64 := by rw [rv64_mulhu_toNat, hQ, hL]
    have h3 : (wQ * wH).toNat = (qEst * (N_HTX l / 2 ^ 64)) % 2 ^ 64 := by rw [BitVec.toNat_mul, hQ, hH]
    have h4 : (rv64_mulhu wQ wH).toNat = (qEst * (N_HTX l / 2 ^ 64)) / 2 ^ 64 := by rw [rv64_mulhu_toNat, hQ, hH]
    have hNsplit : N_HTX l = N_HTX l % 2 ^ 64 + (N_HTX l / 2 ^ 64) * 2 ^ 64 := by omega
    have hPsplit : qEst * N_HTX l = qEst * (N_HTX l % 2 ^ 64) + qEst * (N_HTX l / 2 ^ 64) * 2 ^ 64 := by
      conv_lhs => rw [hNsplit, Nat.mul_add, ← Nat.mul_assoc]
    have hadd := add128_eq (a0 := wQ * wH) (a1 := rv64_mulhu wQ wH) (b0 := rv64_mulhu wQ wL) (b1 := 0#64) (by
      have h0 : (0#64 : Word).toNat = 0 := bv0_toNat
      rw [h0, h2, h3, h4]
      have hbd : qEst * (N_HTX l % 2 ^ 64) / 2 ^ 64 + qEst * (N_HTX l / 2 ^ 64) < 2 ^ 72 := by omega
      have hdm : qEst * (N_HTX l / 2 ^ 64) % 2 ^ 64 + qEst * (N_HTX l / 2 ^ 64) / 2 ^ 64 * 2 ^ 64 =
          qEst * (N_HTX l / 2 ^ 64) := Nat.mod_add_div' _ _
      omega)
    have h0 : (0#64 : Word).toNat = 0 := bv0_toNat
    simp only [BitVec.add_zero] at hadd
    rw [h0, Nat.zero_mul, Nat.add_zero] at hadd
    have hdm1 : qEst * (N_HTX l % 2 ^ 64) % 2 ^ 64 + qEst * (N_HTX l % 2 ^ 64) / 2 ^ 64 * 2 ^ 64 =
        qEst * (N_HTX l % 2 ^ 64) := Nat.mod_add_div' _ _
    have hdm2 : qEst * (N_HTX l / 2 ^ 64) % 2 ^ 64 + qEst * (N_HTX l / 2 ^ 64) / 2 ^ 64 * 2 ^ 64 =
        qEst * (N_HTX l / 2 ^ 64) := Nat.mod_add_div' _ _
    change (wQ * wL).toNat + (wQ * wH + rv64_mulhu wQ wL).toNat * 2 ^ 64 +
          (rv64_mulhu wQ wH + (if BitVec.ult (wQ * wH + rv64_mulhu wQ wL) (rv64_mulhu wQ wL) then 1#64 else 0#64)).toNat * 2 ^ 128 = _
    calc (wQ * wL).toNat + (wQ * wH + rv64_mulhu wQ wL).toNat * 2 ^ 64 +
          (rv64_mulhu wQ wH + (if BitVec.ult (wQ * wH + rv64_mulhu wQ wL) (rv64_mulhu wQ wL) then 1#64 else 0#64)).toNat * 2 ^ 128
        = (wQ * wL).toNat + ((wQ * wH + rv64_mulhu wQ wL).toNat +
            (rv64_mulhu wQ wH + (if BitVec.ult (wQ * wH + rv64_mulhu wQ wL) (rv64_mulhu wQ wL) then 1#64 else 0#64)).toNat * 2 ^ 64) * 2 ^ 64 := by ring
      _ = (wQ * wL).toNat + ((wQ * wH).toNat + (rv64_mulhu wQ wH).toNat * 2 ^ 64 + (rv64_mulhu wQ wL).toNat) * 2 ^ 64 := by rw [hadd]
      _ = (qEst * (N_HTX l % 2 ^ 64) % 2 ^ 64 + qEst * (N_HTX l % 2 ^ 64) / 2 ^ 64 * 2 ^ 64) +
          (qEst * (N_HTX l / 2 ^ 64) % 2 ^ 64 + qEst * (N_HTX l / 2 ^ 64) / 2 ^ 64 * 2 ^ 64) * 2 ^ 64 := by rw [h1, h2, h3, h4]; ring
      _ = qEst * N_HTX l := by rw [hdm1, hdm2, ← hPsplit]
  exact ⟨s4, Steps.of_eq hst2 rfl rfl, hpc4, hProd,
    by simp only [s4, SymState.toState_getReg, chcSym2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx5, hmem_Nlo],
    by simp only [s4, SymState.toState_getReg, chcSym2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx5, hmem_Nhi],
    hreg4, hmem4⟩

/-- Full 3-word unsigned comparison `(a4, a5, a6)` vs `(a1, a3, t3)` starting at word 25. -/
private theorem chc_cmp_full {image : Image} {base : Word}
    (hsub25 : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) chcBlkC25)
    (hsub26 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) chcBlkC26)
    (hsub27 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) chcBlkC27)
    (hsub28 : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) chcBlkC28)
    (hsub29 : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) chcBlkC29)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 25)) :
    let x := (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128
    let p := (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128
    ∃ (k : Nat) (t : MachineState),
      1 ≤ k ∧ k ≤ 5 ∧ Steps image s k k t ∧
      t.pc = (if x < p then base + BitVec.ofNat 64 (4 * 30) else base + BitVec.ofNat 64 (4 * 40)) ∧
      RegsPreserved [] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  dsimp only
  have ha4 := (s.getReg .x14).isLt; have ha5 := (s.getReg .x15).isLt
  have hst25 := symRun_reloc chcSymC25 chcIndepC25 hsub25 s hpc trivial
  set s1 := chcSymC25.res.st.toState s
    (chcSymC25.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
  have hreg1 : RegsPreserved [] s s1 := SymState.regsPreserved chcPresC25 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chcMemNilC25 s _
  by_cases hlt2 : (s.getReg .x16).toNat < (s.getReg .x28).toNat
  · have hlt : (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 <
        (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128 := by omega
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 30) := by
      simp only [s1, SymState.toState_pc, chcSymC25.res, E.eval, BinOp.eval, CmpOp.eval,
        bv_ult_eq, hlt2, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 20#64
    exact ⟨1, s1, by decide, by decide, hst25, by rw [if_pos hlt, hpc1], hreg1, hmem1⟩
  · have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 26) := by
      simp only [s1, SymState.toState_pc, chcSymC25.res, E.eval, BinOp.eval, CmpOp.eval,
        bv_ult_eq, hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 4#64
    obtain ⟨k, t, hk, hst, htpc, hrt, hmt⟩ :=
      chc_cmp_tail hsub26 hsub27 hsub28 hsub29 s1 hpc1
        (by rw [hreg1 .x28 (by simp), hreg1 .x16 (by simp)]; omega)
    have hrx : (s1.getReg .x14).toNat + (s1.getReg .x15).toNat * 2 ^ 64 + (s1.getReg .x16).toNat * 2 ^ 128 =
        (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 := by
      rw [hreg1 .x14 (by simp), hreg1 .x15 (by simp), hreg1 .x16 (by simp)]
    have hrp : (s1.getReg .x11).toNat + (s1.getReg .x13).toNat * 2 ^ 64 + (s1.getReg .x28).toNat * 2 ^ 128 =
        (s.getReg .x11).toNat + (s.getReg .x13).toNat * 2 ^ 64 + (s.getReg .x28).toNat * 2 ^ 128 := by
      rw [hreg1 .x11 (by simp), hreg1 .x13 (by simp), hreg1 .x28 (by simp)]
    rw [hrx, hrp] at htpc
    exact ⟨1 + k, t, by omega, by omega, hst25.trans hst, htpc,
      hreg1.trans hrt (fun _ h => h) (by simp), fun a => (hmt a).trans (hmem1 a)⟩

/-- Words 0..15 (`16` steps, `19` cycles): load `HOUT[0..17)` and compute `qEst = (x / 2^72) / (N / 2^72)`. -/
private theorem chc_setup_qest {image : Image} {base : Word}
    (hcode : CodeAt image base checkHwotsCarryCodeV)
    (hsub0 : CodeAt image base chcBlk0)
    (hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) chcBlk1)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState)
    (hpc : s.pc = base) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (hht : HtParamsTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    let qEst := (hWotsX136 ans / 2 ^ 72) / (N_HTX l / 2 ^ 72)
    ∃ s3 : MachineState,
      Steps image s 16 19 s3 ∧
      s3.pc = (if WOTS_HIT_K * htCarryT l < qEst
        then base + BitVec.ofNat 64 (4 * 49) else base + BitVec.ofNat 64 (4 * 16)) ∧
      s3.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧
      s3.getReg .x14 = ans.extractLsb' 0 64 ∧
      s3.getReg .x15 = ans.extractLsb' 64 64 ∧
      s3.getReg .x16 = (ans.extractLsb' 128 8).zeroExtend 64 ∧
      s3.getReg .x17 = BitVec.ofNat 64 qEst ∧
      s3.getReg .x29 = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) ∧
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17, .x28, .x29] s s3 ∧
      (∀ a, s3.getMem a = s.getMem a) := by
  dsimp only
  have hlbu_code : checkHwotsCarryCodeV[8]? = some 0x01034803#32 := rfl
  obtain ⟨_, hTpos, hTlt64, _, hkh25, _⟩ := nHtx_bounds l hl
  have hhtl := hht l hl
  have hmem_Ntop := hhtl.2.2.2.2.2.2.1
  have hmem_KHT := hhtl.2.2.2.2.2.2.2.1
  have hshl7 : BitVec.ofNat 64 l <<< ((7#64 : Word).toNat % 64) + 0x2c00#64 =
      ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    rw [show (7#64 : Word).toNat % 64 = 7 from rfl, bv_ofNat_shl, show l * 2 ^ 7 = 128 * l by omega,
        BitVec.add_comm]; rfl
  have hobl0 : chcSym0.res.obligs s := by simp [Result.obligs, chcSym0.res, Oblig.all]
  have hst0 := symRun_reloc chcSym0 chcIndep0 hsub0 s hpc hobl0
  set s1 := chcSym0.res.st.toState s (chcSym0.res.pc.eval s + (base - 0x1000#64))
  have hreg1 : RegsPreserved [.x5, .x6, .x14, .x15] s s1 := SymState.regsPreserved chcPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chcMemNil0 s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 8) := by
    simp only [s1, SymState.toState_pc, chcSym0.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc0 base 32#64
  have hs1_x5 : s1.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    simp only [s1, SymState.toState_getReg, chcSym0.res, RegFile.get, E.eval, BinOp.eval, ha0]
    exact hshl7
  have hs1_x6 : s1.getReg .x6 = ADDR_HOUT := by
    simp [s1, chcSym0.res, RegFile.get, E.eval, BinOp.eval, ADDR_HOUT]
  have hs1_x14 : s1.getReg .x14 = ans.extractLsb' 0 64 := by
    simp only [s1, SymState.toState_getReg, chcSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; exact hm0
  have hs1_x15 : s1.getReg .x15 = ans.extractLsb' 64 64 := by
    simp only [s1, SymState.toState_getReg, chcSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; exact hm1
  have hf_lbu : fetch image s1 = some (.base (.LBU .x16 .x6 16#12)) := by
    rw [CodeAt.fetch_at hcode 8 _ hlbu_code s1 hs1_pc, decode_lbu_x16_x6_16]
  have haddr_lbu : s1.getReg .x6 + signExtend12 16#12 = ADDR_HOUT + 16#64 := by rw [hs1_x6]; rfl
  have hst_lbu := Steps.of_lbu hf_lbu (by rw [haddr_lbu]; decide)
  set s2 := (s1.setReg .x16 ((s1.getByte (s1.getReg .x6 + signExtend12 16#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have hreg2 : RegsPreserved [.x5, .x6, .x14, .x15, .x16] s s2 :=
    hreg1.trans ((setReg_regsPreserved (clob := [.x16]) (by decide) s1 _).trans
      (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (by decide) (by decide)
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem1 a
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 9) := by
    change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_x5 : s2.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_x5]
  have hs2_x14 : s2.getReg .x14 = ans.extractLsb' 0 64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_x14]
  have hs2_x15 : s2.getReg .x15 = ans.extractLsb' 64 64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_x15]
  have hs2_x16 : s2.getReg .x16 = (ans.extractLsb' 128 8).zeroExtend 64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_lbu]
    have hm2_s1 : s1.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 := by rw [hmem1]; exact hm2
    rw [getByte_hout16 s1 ans hm2_s1]
  have hobl1 : chcSym1.res.obligs s2 := by
    simp only [Result.obligs, chcSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_x5, true_and, and_true]
    exact ⟨accessValid_htParam l 56 hl (by decide) (by decide),
           accessValid_htParam l 48 hl (by decide) (by decide)⟩
  have hst1 := symRun_reloc chcSym1 chcIndep1 hsub1 s2 hs2_pc hobl1
  set s3 := chcSym1.res.st.toState s2
    (chcSym1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
  have hreg3 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17, .x28, .x29] s s3 :=
    hreg2.trans (SymState.regsPreserved chcPres1 s2 _) (by decide) (by decide)
  have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil chcMemNil1 s2 _ a).trans (hmem2 a)
  have hxtop64 : hWotsX136 ans / 2 ^ 72 < 2 ^ 64 := by have := hWotsX136_lt ans; omega
  have hqEst64 : (hWotsX136 ans / 2 ^ 72) / (N_HTX l / 2 ^ 72) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxtop64
  have hkh64 : WOTS_HIT_K * htCarryT l < 2 ^ 64 := lt_trans hkh25 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
  have hdiv_qEst : rv64_divu (BitVec.ofNat 64 (hWotsX136 ans / 2 ^ 72)) (BitVec.ofNat 64 (N_HTX l / 2 ^ 72)) =
      BitVec.ofNat 64 ((hWotsX136 ans / 2 ^ 72) / (N_HTX l / 2 ^ 72)) :=
    rv64_divu_ofNat _ _ hxtop64 hTpos hTlt64
  have hs2_mNtop : s2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 48#64) =
      BitVec.ofNat 64 (N_HTX l / 2 ^ 72) := by rw [hmem2]; exact hmem_Ntop
  have hs2_mKHT : s2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 56#64) =
      BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) := by rw [hmem2]; exact hmem_KHT
  have hult_kh : BitVec.ult (BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l))
      (BitVec.ofNat 64 ((hWotsX136 ans / 2 ^ 72) / (N_HTX l / 2 ^ 72))) =
      decide (WOTS_HIT_K * htCarryT l < (hWotsX136 ans / 2 ^ 72) / (N_HTX l / 2 ^ 72)) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt hkh64, bv_ofNat_toNat_of_lt hqEst64]
  have hs3_pc : s3.pc = (if WOTS_HIT_K * htCarryT l < (hWotsX136 ans / 2 ^ 72) / (N_HTX l / 2 ^ 72)
      then base + BitVec.ofNat 64 (4 * 49) else base + BitVec.ofNat 64 (4 * 16)) := by
    by_cases h : WOTS_HIT_K * htCarryT l < (hWotsX136 ans / 2 ^ 72) / (N_HTX l / 2 ^ 72)
    · simp only [s3, SymState.toState_pc, chcSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hs2_x5, hs2_x15, hs2_x16, hs2_mNtop, hs2_mKHT, hwots_top64_word, hdiv_qEst, hult_kh,
        h, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 160#64
    · simp only [s3, SymState.toState_pc, chcSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hs2_x5, hs2_x15, hs2_x16, hs2_mNtop, hs2_mKHT, hwots_top64_word, hdiv_qEst, hult_kh,
        h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 28#64
  refine ⟨s3, Steps.of_eq ((hst0.trans hst_lbu).trans hst1)
      rfl rfl,
    hs3_pc,
    (SymState.regsPreserved chcPres1 s2 _ .x5 (by decide)).trans hs2_x5,
    (SymState.regsPreserved chcPres1 s2 _ .x14 (by decide)).trans hs2_x14,
    (SymState.regsPreserved chcPres1 s2 _ .x15 (by decide)).trans hs2_x15,
    (SymState.regsPreserved chcPres1 s2 _ .x16 (by decide)).trans hs2_x16,
    by simp only [s3, SymState.toState_getReg, chcSym1.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, hs2_x5, hs2_x15, hs2_x16, hs2_mNtop, hwots_top64_word, hdiv_qEst],
    by simp only [s3, SymState.toState_getReg, chcSym1.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, hs2_x5, hs2_mKHT],
    hreg3, hmem3⟩

/-- Words 30..39 (`10` steps, `10` cycles): `chc_sub1` adjusts `a7 := q` and computes `rank = x - P + N`. -/
private theorem chc_sub1_step {image : Image} {base : Word}
    (hsubSub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) chcBlkSub1)
    (l x qEst : Nat) (hl : l < 4) (hqEst_eq : qEst = x / N_HTX l + 1) (hqEst64 : qEst < 2 ^ 64)
    (s5 : MachineState) (hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 30))
    (hx17 : s5.getReg .x17 = BitVec.ofNat 64 qEst)
    (hx30 : s5.getReg .x30 = BitVec.ofNat 64 (N_HTX l))
    (hx31 : s5.getReg .x31 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64))
    (hx : (s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + (s5.getReg .x16).toNat * 2 ^ 128 = x)
    (hP : (s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + (s5.getReg .x28).toNat * 2 ^ 128 = qEst * N_HTX l) :
    ∃ s6 : MachineState,
      Steps image s5 10 10 s6 ∧
      s6.pc = base + BitVec.ofNat 64 (4 * 45) ∧
      s6.getReg .x17 = BitVec.ofNat 64 (x / N_HTX l) ∧
      s6.getReg .x11 = BitVec.ofNat 64 (x % N_HTX l % 2 ^ 64) ∧
      s6.getReg .x13 = BitVec.ofNat 64 (x % N_HTX l / 2 ^ 64) ∧
      RegsPreserved [.x7, .x11, .x13, .x17] s5 s6 ∧
      (∀ a, s6.getMem a = s5.getMem a) := by
  have hNpos : 0 < N_HTX l := nHtx_pos l
  have hN112 : N_HTX l < 2 ^ 112 := (nHtx_bounds l hl).1
  have hst := symRun_reloc chcSymSub1 chcIndepSub1 hsubSub1 s5 hpc5 trivial
  set s6 := chcSymSub1.res.st.toState s5
    (chcSymSub1.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
  have hreg6 : RegsPreserved [.x7, .x11, .x13, .x17] s5 s6 := SymState.regsPreserved chcPresSub1 s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil chcMemNilSub1 s5 _
  have hpc6 : s6.pc = base + BitVec.ofNat 64 (4 * 45) := by
    simp only [s6, SymState.toState_pc, chcSymSub1.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 60#64
  have hs6_x17 : s6.getReg .x17 = BitVec.ofNat 64 (x / N_HTX l) := by
    simp only [s6, SymState.toState_getReg, chcSymSub1.res, RegFile.get, E.eval, BinOp.eval, hx17, hqEst_eq]
    exact bv_ofNat_add_neg1 (by omega)
  have hrem_lt : x % N_HTX l < 2 ^ 128 :=
    lt_trans (lt_trans (Nat.mod_lt x hNpos) hN112) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
  have hNlo_eq : (BitVec.ofNat 64 (N_HTX l)).toNat = N_HTX l % 2 ^ 64 := BitVec.toNat_ofNat _ _
  have hNhi_eq : (BitVec.ofNat 64 (N_HTX l / 2 ^ 64)).toNat = N_HTX l / 2 ^ 64 :=
    bv_ofNat_toNat_of_lt (by omega)
  have hmod128 : ((s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 +
      ((s5.getReg .x30).toNat + (s5.getReg .x31).toNat * 2 ^ 64)) % 2 ^ 128 =
      ((s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) % 2 ^ 128 := by
    have h3 : (s5.getReg .x30).toNat + (s5.getReg .x31).toNat * 2 ^ 64 = N_HTX l := by
      rw [hx30, hx31, hNlo_eq, hNhi_eq]; omega
    have h4 : x + N_HTX l = qEst * N_HTX l + x % N_HTX l := by
      rw [hqEst_eq, Nat.add_mul, Nat.one_mul]; have hd := Nat.div_add_mod x (N_HTX l)
      rw [Nat.mul_comm] at hd; conv_lhs => rw [← hd]
      exact Nat.add_right_comm _ _ _
    have h5 : (x + N_HTX l) % 2 ^ 128 =
        ((s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + N_HTX l) % 2 ^ 128 := by
      rw [← hx]
      have : (s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + (s5.getReg .x16).toNat * 2 ^ 128 + N_HTX l =
          ((s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + N_HTX l) + (s5.getReg .x16).toNat * 2 ^ 128 :=
        Nat.add_right_comm _ _ _
      rw [this, Nat.add_mul_mod_self_right]
    have h6 : (qEst * N_HTX l + x % N_HTX l) % 2 ^ 128 =
        ((s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) % 2 ^ 128 := by
      rw [← hP]
      have : (s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + (s5.getReg .x28).toNat * 2 ^ 128 + x % N_HTX l =
          ((s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) + (s5.getReg .x28).toNat * 2 ^ 128 :=
        Nat.add_right_comm _ _ _
      rw [this, Nat.add_mul_mod_self_right]
    rw [h3]; exact h5.symm.trans ((congrArg (· % 2 ^ 128) h4).trans h6)
  have hs6_rank : (s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 = x % N_HTX l := by
    have hsub := sub128_add128_eq (a0 := s5.getReg .x14) (a1 := s5.getReg .x15)
      (p0 := s5.getReg .x11) (p1 := s5.getReg .x13)
      (n0 := s5.getReg .x30) (n1 := s5.getReg .x31) (x % N_HTX l) hrem_lt hmod128
    simp only [s6, SymState.toState_getReg, chcSymSub1.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
    exact hsub
  have hlo : s6.getReg .x11 = BitVec.ofNat 64 (x % N_HTX l % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (pow_pos (by decide : 0 < 2) 64)), ← hs6_rank,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (s6.getReg .x11).isLt]
  have hhi : s6.getReg .x13 = BitVec.ofNat 64 (x % N_HTX l / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    have hlt64 : x % N_HTX l / 2 ^ 64 < 2 ^ 64 := by
      rw [← hs6_rank, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) 64),
          Nat.div_eq_of_lt (s6.getReg .x11).isLt, Nat.zero_add]
      exact (s6.getReg .x13).isLt
    rw [bv_ofNat_toNat_of_lt hlt64, ← hs6_rank, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) 64),
        Nat.div_eq_of_lt (s6.getReg .x11).isLt, Nat.zero_add]
  exact ⟨s6, Steps.of_eq hst rfl rfl,
    hpc6, hs6_x17, hlo, hhi, hreg6, hmem6⟩

/-- Words 40..44: `chc_ge` checks `a7 < KH_T` (1 cyc -> fail at 49, or 5 cyc -> `rank = x - P` at 45). -/
private theorem chc_ge_step {image : Image} {base : Word}
    (hsubGe0 : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) chcBlkGe0)
    (hsubGe1 : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) chcBlkGe1)
    (l x qEst : Nat) (hl : l < 4) (hqEst_eq : qEst = x / N_HTX l) (hqEst64 : qEst < 2 ^ 64)
    (s5 : MachineState) (hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 40))
    (hx17 : s5.getReg .x17 = BitVec.ofNat 64 qEst)
    (hx29 : s5.getReg .x29 = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l))
    (hx : (s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + (s5.getReg .x16).toNat * 2 ^ 128 = x)
    (hP : (s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + (s5.getReg .x28).toNat * 2 ^ 128 = qEst * N_HTX l) :
    ∃ s7 : MachineState,
      Steps image s5 (if qEst < WOTS_HIT_K * htCarryT l then 5 else 1)
        (if qEst < WOTS_HIT_K * htCarryT l then 5 else 1) s7 ∧
      s7.pc = (if qEst < WOTS_HIT_K * htCarryT l
        then base + BitVec.ofNat 64 (4 * 45) else base + BitVec.ofNat 64 (4 * 49)) ∧
      (qEst < WOTS_HIT_K * htCarryT l →
        s7.getReg .x11 = BitVec.ofNat 64 (x % N_HTX l % 2 ^ 64) ∧
        s7.getReg .x13 = BitVec.ofNat 64 (x % N_HTX l / 2 ^ 64)) ∧
      RegsPreserved [.x7, .x11, .x13] s5 s7 ∧
      (∀ a, s7.getMem a = s5.getMem a) := by
  have hNpos : 0 < N_HTX l := nHtx_pos l
  obtain ⟨hN112, _, _, _, hkh25, _⟩ := nHtx_bounds l hl
  have hkh64 : WOTS_HIT_K * htCarryT l < 2 ^ 64 := lt_trans hkh25 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
  have hstGe0 := symRun_reloc chcSymGe0 chcIndepGe0 hsubGe0 s5 hpc5 trivial
  set s6 := chcSymGe0.res.st.toState s5
    (chcSymGe0.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 40) - 0x1000#64))
  have hreg6 : RegsPreserved [] s5 s6 := SymState.regsPreserved chcPresGe0 s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil chcMemNilGe0 s5 _
  have hult_ge : BitVec.ult (BitVec.ofNat 64 qEst) (BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l)) =
      decide (qEst < WOTS_HIT_K * htCarryT l) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt hqEst64, bv_ofNat_toNat_of_lt hkh64]
  by_cases hqlt : qEst < WOTS_HIT_K * htCarryT l
  · have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 41) := by
      simp only [s6, SymState.toState_pc, chcSymGe0.res, E.eval, BinOp.eval, CmpOp.eval,
        hx17, hx29, hult_ge, hqlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 4#64
    have hstGe1 := symRun_reloc chcSymGe1 chcIndepGe1 hsubGe1 s6 hs6_pc trivial
    set s7 := chcSymGe1.res.st.toState s6
      (chcSymGe1.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 41) - 0x1000#64))
    have hreg7 : RegsPreserved [.x7, .x11, .x13] s5 s7 :=
      hreg6.trans (SymState.regsPreserved chcPresGe1 s6 _) (by simp) (fun _ h => h)
    have hmem7 : ∀ a, s7.getMem a = s5.getMem a := fun a =>
      (SymState.memEq_of_nil chcMemNilGe1 s6 _ a).trans (hmem6 a)
    have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 45) := by
      simp only [s7, SymState.toState_pc, chcSymGe1.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 41)) 16#64
    have hrem_lt : x % N_HTX l < 2 ^ 128 :=
      lt_trans (lt_trans (Nat.mod_lt x hNpos) hN112) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
    have h1 : (s6.getReg .x14).toNat + (s6.getReg .x15).toNat * 2 ^ 64 + (s6.getReg .x16).toNat * 2 ^ 128 = x := by
      rw [hreg6 .x14 (by simp), hreg6 .x15 (by simp), hreg6 .x16 (by simp)]; exact hx
    have h2 : (s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 + (s6.getReg .x28).toNat * 2 ^ 128 = qEst * N_HTX l := by
      rw [hreg6 .x11 (by simp), hreg6 .x13 (by simp), hreg6 .x28 (by simp)]; exact hP
    have hmod_ge : ((s6.getReg .x14).toNat + (s6.getReg .x15).toNat * 2 ^ 64) % 2 ^ 128 =
        ((s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) % 2 ^ 128 := by
      have hA : x % 2 ^ 128 = ((s6.getReg .x14).toNat + (s6.getReg .x15).toNat * 2 ^ 64) % 2 ^ 128 := by
        rw [← h1, Nat.add_mul_mod_self_right]
      have hB : (qEst * N_HTX l + x % N_HTX l) % 2 ^ 128 =
          ((s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) % 2 ^ 128 := by
        rw [← h2]
        have : (s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 + (s6.getReg .x28).toNat * 2 ^ 128 + x % N_HTX l =
            ((s6.getReg .x11).toNat + (s6.getReg .x13).toNat * 2 ^ 64 + x % N_HTX l) + (s6.getReg .x28).toNat * 2 ^ 128 :=
          Nat.add_right_comm _ _ _
        rw [this, Nat.add_mul_mod_self_right]
      have hx_eq : x = qEst * N_HTX l + x % N_HTX l := by
        rw [hqEst_eq]; have hdm := Nat.div_add_mod x (N_HTX l); rw [Nat.mul_comm] at hdm; exact hdm.symm
      exact hA.symm.trans ((congrArg (· % 2 ^ 128) hx_eq).trans hB)
    have hs7_rank : (s7.getReg .x11).toNat + (s7.getReg .x13).toNat * 2 ^ 64 = x % N_HTX l := by
      simp only [s7, SymState.toState_getReg, chcSymGe1.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
      exact sub128_mod_eq (x % N_HTX l) hrem_lt hmod_ge
    have hlo : s7.getReg .x11 = BitVec.ofNat 64 (x % N_HTX l % 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (pow_pos (by decide : 0 < 2) 64)), ← hs7_rank,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (s7.getReg .x11).isLt]
    have hhi : s7.getReg .x13 = BitVec.ofNat 64 (x % N_HTX l / 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq
      have hlt64 : x % N_HTX l / 2 ^ 64 < 2 ^ 64 := by
        rw [← hs7_rank, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) 64),
            Nat.div_eq_of_lt (s7.getReg .x11).isLt, Nat.zero_add]
        exact (s7.getReg .x13).isLt
      rw [bv_ofNat_toNat_of_lt hlt64, ← hs7_rank, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) 64),
          Nat.div_eq_of_lt (s7.getReg .x11).isLt, Nat.zero_add]
    refine ⟨s7, Steps.of_eq (hstGe0.trans hstGe1) (by rw [if_pos hqlt]; rfl)
        (by rw [if_pos hqlt]; rfl),
      by rw [if_pos hqlt, hs7_pc], fun _ => ⟨hlo, hhi⟩, hreg7, hmem7⟩
  · have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 49) := by
      simp only [s6, SymState.toState_pc, chcSymGe0.res, E.eval, BinOp.eval, CmpOp.eval,
        hx17, hx29, hult_ge, hqlt, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 36#64
    refine ⟨s6, Steps.of_eq hstGe0 (by rw [if_neg hqlt]; rfl) (by rw [if_neg hqlt]; rfl),
      by rw [if_neg hqlt, hs6_pc], fun h => absurd h hqlt,
      hreg6.mono (by simp), hmem6⟩

/-- Verified relocatable RV64IM specification for `check_hwots_carry` (`51` words, zero memory writes,
    tight cycle bounds: `≤ 62` cycles on accept, `≤ 48` cycles on reject):
    matches `Codebook.decodeHWotsCarry l ans` bit-for-bit.
    Returns `a0 = 1/0`, and on accept `a1 = rank % 2^64`, `a2 = carry`, `a3 = rank / 2^64`
    with `rank = hWotsX136 ans % N_HTX l < N_HTX l` and `carry = (hWotsX136 ans / N_HTX l) % htCarryT l < htCarryT l`. -/
theorem checkHwotsCarry_spec {image : Image} {base : Word}
    (hcode : CodeAt image base checkHwotsCarryCodeV)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState)
    (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (hht : HtParamsTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ (if UnrankWots.hwotsCarryOk l ans then 44 else 33) ∧
      c ≤ (if UnrankWots.hwotsCarryOk l ans then 62 else 48) ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if UnrankWots.hwotsCarryOk l ans then 1#64 else 0#64) ∧
      (UnrankWots.hwotsCarryOk l ans →
        let rank := hWotsX136 ans % N_HTX l
        let carry := (hWotsX136 ans / N_HTX l) % htCarryT l
        t.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 carry ∧
        t.getReg .x13 = BitVec.ofNat 64 (rank / 2 ^ 64)) ∧
      RegsPreserved UnrankWots.checkHwotsCarryClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hretOk   : checkHwotsCarryCodeV[48]? = some 0x00008067#32 := rfl
  have hretFail : checkHwotsCarryCodeV[50]? = some 0x00008067#32 := rfl
  have hsub0    : CodeAt image base chcBlk0 := by simpa [chcBlk0] using CodeAt.sub hcode 0 8 (by decide)
  have hsub1    : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) chcBlk1 := CodeAt.sub hcode 9 7 (by decide)
  have hsub2    : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) chcBlk2 := CodeAt.sub hcode 16 9 (by decide)
  have hsub25   : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) chcBlkC25 := CodeAt.sub hcode 25 1 (by decide)
  have hsub26   : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) chcBlkC26 := CodeAt.sub hcode 26 1 (by decide)
  have hsub27   : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) chcBlkC27 := CodeAt.sub hcode 27 1 (by decide)
  have hsub28   : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) chcBlkC28 := CodeAt.sub hcode 28 1 (by decide)
  have hsub29   : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) chcBlkC29 := CodeAt.sub hcode 29 1 (by decide)
  have hsubSub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) chcBlkSub1 := CodeAt.sub hcode 30 10 (by decide)
  have hsubGe0  : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) chcBlkGe0 := CodeAt.sub hcode 40 1 (by decide)
  have hsubGe1  : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) chcBlkGe1 := CodeAt.sub hcode 41 4 (by decide)
  have hsubOk   : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) chcBlkOk := CodeAt.sub hcode 45 3 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) chcBlkFail := CodeAt.sub hcode 49 1 (by decide)
  set x := hWotsX136 ans
  set qEst := (x / 2 ^ 72) / (N_HTX l / 2 ^ 72)
  have hx136 : x < 2 ^ 136 := hWotsX136_lt ans
  have hNpos : 0 < N_HTX l := nHtx_pos l
  have hqEst64 : qEst < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hqProps := q_est_props (x := x) hl hx136
  -- 1. Words 0..15
  obtain ⟨s3, hst01, hs3_pc, hs3_x5, hs3_x14, hs3_x15, hs3_x16, hs3_x17, hs3_x29, hreg3, hmem3⟩ :=
    chc_setup_qest hcode hsub0 hsub1 l hl ans s hpc ha0 hht hm0 hm1 hm2
  by_cases hgt : WOTS_HIT_K * htCarryT l < qEst
  · have hnotOk : ¬ UnrankWots.hwotsCarryOk l ans := fun hok => by have := hqProps.2.1 hok; omega
    rw [if_pos hgt] at hs3_pc
    obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := chc_fail_finish hcode hsubFail hretFail s3 hs3_pc
    exact ⟨18, 21, t, by simp [hnotOk], by simp [hnotOk], hst01.trans hstF,
      htpc.trans (congrArg (· &&& ~~~1#64) (hreg3 .x1 (by decide))),
      by simp [htx10, hnotOk], fun h => absurd h hnotOk,
      hreg3.trans hrf (by decide) (by decide), fun a => (hmf a).trans (hmem3 a)⟩
  · have hqEst_le : qEst ≤ WOTS_HIT_K * htCarryT l := by omega
    obtain ⟨hqCase, hP136⟩ := hqProps.2.2 hqEst_le
    change qEst = x / N_HTX l ∨ qEst = x / N_HTX l + 1 at hqCase
    change qEst * N_HTX l < 2 ^ 136 at hP136
    rw [if_neg hgt] at hs3_pc
    -- 2. Words 16..24 (mul136) + words 25..29 (cmp)
    have hht3 : HtParamsTableAt s3 := by intro l' hl'; have := hht l' hl'; simpa [hmem3] using this
    obtain ⟨s4, hst2, hpc4, hProd, hs4_x30, hs4_x31, hreg2', hmem2'⟩ :=
      chc_mul136 hsub2 l qEst hl hqEst64 hP136 s3 hs3_pc hs3_x5 hs3_x17 hht3
    have hreg4 : RegsPreserved UnrankWots.checkHwotsCarryClob s s4 := hreg3.trans hreg2' (by decide) (by decide)
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (hmem2' a).trans (hmem3 a)
    have hx_s4 : (s4.getReg .x14).toNat + (s4.getReg .x15).toNat * 2 ^ 64 + (s4.getReg .x16).toNat * 2 ^ 128 = x := by
      rw [(hreg2' .x14 (by decide)).trans hs3_x14, (hreg2' .x15 (by decide)).trans hs3_x15,
          (hreg2' .x16 (by decide)).trans hs3_x16, bv_zeroExtend8_toNat]
      exact (hWotsX136_decomp ans).symm
    obtain ⟨kc, s5, _, hkc, hstc, hpc5, hrc, hmc⟩ :=
      chc_cmp_full hsub25 hsub26 hsub27 hsub28 hsub29 s4 hpc4
    rw [hx_s4, hProd] at hpc5
    have hreg5 : RegsPreserved UnrankWots.checkHwotsCarryClob s s5 := hreg4.trans hrc (fun _ h => h) (by simp)
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => (hmc a).trans (hmem4 a)
    have hs5_x5 : s5.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) :=
      (hrc .x5 (by simp)).trans ((hreg2' .x5 (by decide)).trans hs3_x5)
    have hs5_x17 : s5.getReg .x17 = BitVec.ofNat 64 qEst :=
      (hrc .x17 (by simp)).trans ((hreg2' .x17 (by decide)).trans hs3_x17)
    have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) :=
      (hrc .x29 (by simp)).trans ((hreg2' .x29 (by decide)).trans hs3_x29)
    have hs5_x30 : s5.getReg .x30 = BitVec.ofNat 64 (N_HTX l) := (hrc .x30 (by simp)).trans hs4_x30
    have hs5_x31 : s5.getReg .x31 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) := (hrc .x31 (by simp)).trans hs4_x31
    have hx_s5 : (s5.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 + (s5.getReg .x16).toNat * 2 ^ 128 = x := by
      rw [hrc .x14 (by simp), hrc .x15 (by simp), hrc .x16 (by simp)]; exact hx_s4
    have hP_s5 : (s5.getReg .x11).toNat + (s5.getReg .x13).toNat * 2 ^ 64 + (s5.getReg .x28).toNat * 2 ^ 128 = qEst * N_HTX l := by
      rw [hrc .x11 (by simp), hrc .x13 (by simp), hrc .x28 (by simp)]; exact hProd
    by_cases hxltP : x < qEst * N_HTX l
    · -- 3a. chc_sub1: qEst = q + 1 -> ACCEPT
      have hqEst_eq : qEst = x / N_HTX l + 1 := by
        rcases hqCase with h0 | h1
        · exfalso; rw [h0] at hxltP; exact not_lt.mpr (Nat.div_mul_le_self x (N_HTX l)) hxltP
        · exact h1
      have hok : UnrankWots.hwotsCarryOk l ans := by
        unfold UnrankWots.hwotsCarryOk
        have hd := Nat.div_add_mod x (N_HTX l); have hm := Nat.mod_lt x hNpos
        have hle1 : (x / N_HTX l + 1) * N_HTX l ≤ WOTS_HIT_K * htCarryT l * N_HTX l :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_comm] at hd; rw [Nat.add_mul, Nat.one_mul] at hle1
        have hlt := Nat.add_lt_add_left hm (x / N_HTX l * N_HTX l); rw [hd] at hlt
        exact lt_of_lt_of_le hlt hle1
      rw [if_pos hxltP] at hpc5
      obtain ⟨s6, hstSub1, hs6_pc, hs6_x17, hs6_x11, hs6_x13, hreg6', hmem6'⟩ :=
        chc_sub1_step hsubSub1 l x qEst hl hqEst_eq hqEst64 s5 hpc5 hs5_x17 hs5_x30 hs5_x31 hx_s5 hP_s5
      have hreg6 : RegsPreserved UnrankWots.checkHwotsCarryClob s s6 := hreg5.trans hreg6' (fun _ h => h) (by decide)
      have hmem6 : ∀ a, s6.getMem a = s.getMem a := fun a => (hmem6' a).trans (hmem5 a)
      have hht6 : HtParamsTableAt s6 := by intro l' hl'; have := hht l' hl'; simpa [hmem6] using this
      obtain ⟨t, hstOk, htpc, htx10, htx11, htx12, htx13, hrok, hmok⟩ :=
        chc_ok_finish hcode hsubOk hretOk l (x / N_HTX l) hl (Nat.lt_of_le_of_lt (by omega : x / N_HTX l ≤ qEst) hqEst64) s6 hs6_pc
          ((hreg6' .x5 (by decide)).trans hs5_x5) hs6_x17 hht6
      exact ⟨16 + 9 + kc + 10 + 4, 19 + 21 + kc + 10 + 7, t,
        by rw [if_pos hok]; omega, by rw [if_pos hok]; omega,
        (((hst01.trans hst2).trans hstc).trans hstSub1).trans hstOk,
        htpc.trans (congrArg (· &&& ~~~1#64) (hreg6 .x1 (by decide))),
        by simp [htx10, hok],
        fun _ => ⟨htx11.trans hs6_x11, htx12, htx13.trans hs6_x13⟩,
        hreg6.trans hrok (fun _ h => h) (by decide),
        fun a => (hmok a).trans (hmem6 a)⟩
    · -- 3b. chc_ge: qEst = q
      have hqEst_eq : qEst = x / N_HTX l := by
        rcases hqCase with h0 | h1
        · exact h0
        · exfalso; rw [h1, Nat.add_mul, Nat.one_mul] at hxltP
          have hd := Nat.div_add_mod x (N_HTX l); have hm := Nat.mod_lt x hNpos
          rw [Nat.mul_comm] at hd; have hlt := Nat.add_lt_add_left hm (x / N_HTX l * N_HTX l); rw [hd] at hlt; exact hxltP hlt
      rw [if_neg hxltP] at hpc5
      obtain ⟨s7, hstGe, hs7_pc, hs7_rank, hreg7', hmem7'⟩ :=
        chc_ge_step hsubGe0 hsubGe1 l x qEst hl hqEst_eq hqEst64 s5 hpc5 hs5_x17 hs5_x29 hx_s5 hP_s5
      have hreg7 : RegsPreserved UnrankWots.checkHwotsCarryClob s s7 := hreg5.trans hreg7' (fun _ h => h) (by decide)
      have hmem7 : ∀ a, s7.getMem a = s.getMem a := fun a => (hmem7' a).trans (hmem5 a)
      by_cases hqlt : qEst < WOTS_HIT_K * htCarryT l
      · have hok : UnrankWots.hwotsCarryOk l ans := by
          unfold UnrankWots.hwotsCarryOk
          have hd := Nat.div_add_mod x (N_HTX l); have hm := Nat.mod_lt x hNpos
          have hle1 : (x / N_HTX l + 1) * N_HTX l ≤ WOTS_HIT_K * htCarryT l * N_HTX l :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.mul_comm] at hd; rw [Nat.add_mul, Nat.one_mul] at hle1
          have hlt := Nat.add_lt_add_left hm (x / N_HTX l * N_HTX l); rw [hd] at hlt
          exact lt_of_lt_of_le hlt hle1
        rw [if_pos hqlt] at hstGe hs7_pc
        obtain ⟨hs7_x11, hs7_x13⟩ := hs7_rank hqlt
        have hht7 : HtParamsTableAt s7 := by intro l' hl'; have := hht l' hl'; simpa [hmem7] using this
        obtain ⟨t, hstOk, htpc, htx10, htx11, htx12, htx13, hrok, hmok⟩ :=
          chc_ok_finish hcode hsubOk hretOk l (x / N_HTX l) hl (Nat.lt_of_le_of_lt (by omega : x / N_HTX l ≤ qEst) hqEst64) s7 hs7_pc
            ((hreg7' .x5 (by decide)).trans hs5_x5)
            ((hreg7' .x17 (by decide)).trans (hs5_x17.trans (by rw [hqEst_eq]))) hht7
        exact ⟨16 + 9 + kc + 5 + 4, 19 + 21 + kc + 5 + 7, t,
          by rw [if_pos hok]; omega, by rw [if_pos hok]; omega,
          (((hst01.trans hst2).trans hstc).trans hstGe).trans hstOk,
          htpc.trans (congrArg (· &&& ~~~1#64) (hreg7 .x1 (by decide))),
          by simp [htx10, hok],
          fun _ => ⟨htx11.trans hs7_x11, htx12, htx13.trans hs7_x13⟩,
          hreg7.trans hrok (fun _ h => h) (by decide),
          fun a => (hmok a).trans (hmem7 a)⟩
      · have hnotOk : ¬ UnrankWots.hwotsCarryOk l ans := by
          unfold UnrankWots.hwotsCarryOk
          have h1 : WOTS_HIT_K * htCarryT l * N_HTX l ≤ qEst * N_HTX l := Nat.mul_le_mul_right _ (by omega)
          exact not_lt.mpr (le_trans h1 (not_lt.mp hxltP))
        rw [if_neg hqlt] at hstGe hs7_pc
        obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := chc_fail_finish hcode hsubFail hretFail s7 hs7_pc
        exact ⟨16 + 9 + kc + 1 + 2, 19 + 21 + kc + 1 + 2, t,
          by rw [if_neg hnotOk]; omega, by rw [if_neg hnotOk]; omega,
          (((hst01.trans hst2).trans hstc).trans hstGe).trans hstF,
          htpc.trans (congrArg (· &&& ~~~1#64) (hreg7 .x1 (by decide))),
          by simp [htx10, hnotOk], fun h => absurd h hnotOk,
          hreg7.trans hrf (fun _ h => h) (by decide),
          fun a => (hmf a).trans (hmem7 a)⟩



end ShrincsGolfCandidate.Bgs4.Machine.UnrankWotsV
