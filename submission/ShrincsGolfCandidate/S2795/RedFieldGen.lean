-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import VCVio.OracleComp.Constructions.SampleableType

/-!
# Polynomial starts over any prime field (`RedFieldGen.lean`)

`p` is any prime, `n` any number of coefficients, and `pt` gives every chain `c : ι` its point, all different and below `p`.
The starts of any `n` different chains are a bijective function of the coefficients (`wise`); every further start is fixed by them
(`eval_eq_interp`); with `n - 1` of them fixed it is a bijective function of the last one (`eval_interp_update_bijective`).
Same shape as `M167_2832.Pis2.PisFamily`.
-/

namespace ShrincsGolfCandidate.S2795.Red.Gen

open OracleComp OracleSpec OracleComp.EvalDist

/-- Horner value of a coefficient list at `x`, modulo `p`. -/
def polyP (p x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + x * polyP p x cs) % p

theorem polyP_lt {p : Nat} (hp : 0 < p) (x : Nat) : ∀ cs, polyP p x cs < p
  | [] => hp
  | _ :: _ => Nat.mod_lt _ hp

theorem polyP_cast (p x : Nat) : ∀ (n : Nat) (f : Fin n → Nat),
    (polyP p x (List.ofFn f) : ZMod p) = ∑ j : Fin n, (x : ZMod p) ^ j.val * (f j : ZMod p)
  | 0, f => by simp [polyP]
  | n + 1, f => by
    rw [List.ofFn_succ, polyP, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, polyP_cast p x n, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc]

theorem cast_inj_of_lt {p a b : Nat} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; exact h

variable {p : Nat} [hp : Fact p.Prime] {ι : Type} {n : Nat}

/-- Start of chain `c` for the coefficients `a`. -/
def eval (pt : ι → Nat) (a : Fin n → Fin p) (c : ι) : Fin p :=
  ⟨polyP p (pt c) (List.ofFn fun j => (a j).val), polyP_lt hp.out.pos _ _⟩

/-- The `n` lowest base-`p` digits of `X`. -/
def digits (p n : Nat) [hp : Fact p.Prime] (X : Nat) : Fin n → Fin p := fun j => ⟨X / p ^ j.val % p, Nat.mod_lt _ hp.out.pos⟩

/-- Different points below `p`. -/
structure Points (p : Nat) (pt : ι → Nat) : Prop where
  lt : ∀ c, pt c < p
  inj : Function.Injective pt

variable {pt : ι → Nat}

/-- **Interpolation**: at any `n` different chains, coefficients to starts is a bijection. -/
theorem wise (h : Points p pt) (x : Fin n → ι) (hx : Function.Injective x) :
    Function.Bijective (fun (a : Fin n → Fin p) i => eval pt a (x i)) := by
  rw [← Finite.injective_iff_bijective]
  intro a b hab
  have hv : Function.Injective fun i => ((pt (x i) : Nat) : ZMod p) := fun i j e =>
    hx (h.inj (cast_inj_of_lt (h.lt _) (h.lt _) e))
  have hunit : IsUnit (Matrix.vandermonde fun i => ((pt (x i) : Nat) : ZMod p)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hv))
  have key := Matrix.mulVec_injective_of_isUnit hunit
    (a₁ := fun j => ((a j).val : ZMod p)) (a₂ := fun j => ((b j).val : ZMod p)) (by
      funext i
      have e := congrArg (fun y : Fin p => (y.val : ZMod p)) (congrFun hab i)
      simp only [eval, polyP_cast] at e
      simpa only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using e)
  funext j
  exact Fin.ext (cast_inj_of_lt (a j).isLt (b j).isLt (congrFun key j))

/-- Coefficients with given starts at the chains `x`. -/
noncomputable def interp (h : Points p pt) (x : Fin n → ι) (hx : Function.Injective x) : (Fin n → Fin p) ≃ (Fin n → Fin p) :=
  (Equiv.ofBijective _ (wise h x hx)).symm

theorem eval_interp (h : Points p pt) (x : Fin n → ι) (hx : Function.Injective x) (vals : Fin n → Fin p) (i : Fin n) :
    eval pt (interp h x hx vals) (x i) = vals i := congrFun ((Equiv.ofBijective _ (wise h x hx)).apply_symm_apply vals) i

theorem interp_eval (h : Points p pt) (x : Fin n → ι) (hx : Function.Injective x) (a : Fin n → Fin p) :
    interp h x hx (fun i => eval pt a (x i)) = a := (Equiv.ofBijective _ (wise h x hx)).symm_apply_apply a

/-- Every start is fixed by the starts at `n` different chains. -/
theorem eval_eq_interp (h : Points p pt) (x : Fin n → ι) (hx : Function.Injective x) (a : Fin n → Fin p) (c : ι) :
    eval pt a c = eval pt (interp h x hx fun i => eval pt a (x i)) c := by rw [interp_eval]

/-- With `n - 1` of the `n` starts fixed, the start of a further chain is a bijective function of the remaining one. -/
theorem eval_interp_update_bijective (h : Points p pt) (x : Fin n → ι) (hx : Function.Injective x) (c : ι) (hc : ∀ i, x i ≠ c)
    (i0 : Fin n) (vals : Fin n → Fin p) :
    Function.Bijective fun u : Fin p => eval pt (interp h x hx (Function.update vals i0 u)) c := by
  rw [← Finite.injective_iff_bijective]
  intro u u' huu
  have hy : Function.Injective (Function.update x i0 c) := by
    intro i j hij
    by_cases hi : i = i0 <;> by_cases hj : j = i0
    · rw [hi, hj]
    · rw [hi, Function.update_self, Function.update_of_ne hj] at hij; exact absurd hij.symm (hc j)
    · rw [hj, Function.update_self, Function.update_of_ne hi] at hij; exact absurd hij (hc i)
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij; exact hx hij
  have haa := (wise h _ hy).injective (a₁ := interp h x hx (Function.update vals i0 u))
    (a₂ := interp h x hx (Function.update vals i0 u')) (by
      funext i
      by_cases hi : i = i0
      · subst hi; simp only [Function.update_self]; exact huu
      · simp only [Function.update_of_ne hi]
        rw [eval_interp, eval_interp, Function.update_of_ne hi, Function.update_of_ne hi])
  have hu := eval_interp h x hx (Function.update vals i0 u) i0
  have hu' := eval_interp h x hx (Function.update vals i0 u') i0
  rw [Function.update_self] at hu hu'
  rw [← hu, ← hu', haa]

/-- **Uniform coefficients give independent uniform starts** at any `n` different chains. -/
theorem starts_uniform [NeZero p] (h : Points p pt) (x : Fin n → ι) (hx : Function.Injective x) :
    𝒮[(fun (a : Fin n → Fin p) i => eval pt a (x i)) <$> ($ᵗ (Fin n → Fin p))] = 𝒮[$ᵗ (Fin n → Fin p)] :=
  evalSPMF_ext fun y => probOutput_map_bijective_uniformSample (Fin n → Fin p) (wise h x hx) y

end ShrincsGolfCandidate.S2795.Red.Gen
