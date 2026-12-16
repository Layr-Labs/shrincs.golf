-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54.Prime
import ShrincsGolfCandidate.S54.Stride
import ShrincsGolfCandidate.S2795.RedBillMass

/-! A single private reply supplies both the start and the nonzero step. -/
namespace ShrincsGolfCandidate.S54

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Red (card_range_mul_filter probEvent_uniform_toNat_le)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr card_fiber_mod_le)
open scoped ENNReal

noncomputable section

abbrev Salt := ZMod modulus
abbrev Seed := Stride.Seed modulus

def lineG (z : Seed) (i : ℕ) : Salt := z.1 + (i : Salt) * z.2.val

private theorem step_lt (v : ℕ) : v % (modulus - 1) + 1 < modulus := by
  have := Nat.mod_lt v (show 0 < modulus - 1 by decide)
  omega

def step (v : ℕ) : Saltˣ :=
  Units.mk0 ((v % (modulus - 1) + 1 : ℕ) : Salt) (by
    intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (step_lt v), ZMod.val_zero] at e
    omega)

theorem step_val (v : ℕ) : (step v).val.val = v % (modulus - 1) + 1 := by
  change ZMod.val (n := modulus) (↑(v % (modulus - 1) + 1)) = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (step_lt v)]

def seedOf (x : BitVec 256) : Seed :=
  (↑(x.toNat % 2^128 : ℕ), step (x.toNat / 2^128))

def r0Dist : ProbComp Seed := seedOf <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))

def mass (z : Seed) := Pr[= z | r0Dist].toReal

theorem mass_sum : ∑ z, mass z = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun _ _ => probOutput_ne_top)]
  have he := tsum_probOutput_eq_sub r0Dist
  rw [tsum_fintype] at he
  rw [he]
  simp

/-- Count a seed's preimages by splitting the 256-bit range at its midpoint. -/
theorem atom (z : Seed) :
    mass z ≤ (1+1/2^37)^2 / ((modulus : ℝ) * (↑(modulus-1 : ℕ) : ℝ)) := by
  let lo := fun u : ℕ => u % modulus = z.1.val
  let hi := fun v : ℕ => v % (modulus-1) = z.2.val.val - 1
  let bound := (2^128 / modulus + 1) * (2^128 / (modulus-1) + 1)
  have he : Pr[= z | r0Dist] ≤ fr bound (2^256) := by
    unfold r0Dist
    rw [probOutput_map]
    refine (probEvent_uniform_toNat_le 256 (fun n => lo (n % 2^128) ∧ hi (n / 2^128)) _ ?_).trans ?_
    · intro x hx
      change seedOf x = z at hx
      unfold lo hi
      rw [← hx]
      simp only [seedOf, ZMod.val_natCast, step_val, Nat.add_sub_cancel, and_self]
    · apply ENNReal.div_le_div_right
      apply Nat.cast_le.mpr
      rw [show (2:ℕ)^256 = 2^128 * 2^128 by decide, card_range_mul_filter _ lo hi]
      exact Nat.mul_le_mul (card_fiber_mod_le _ _ _) (card_fiber_mod_le _ _ _)
  have hr := ENNReal.toReal_mono (show fr bound (2^256) ≠ ⊤ from
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)) he
  refine hr.trans ?_
  rw [fr, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  norm_num [bound, modulus]

end
end ShrincsGolfCandidate.S54
