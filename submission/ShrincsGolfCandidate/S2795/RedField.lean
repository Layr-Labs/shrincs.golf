-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.RedFieldPrime
import ShrincsGolfCandidate.S2795.RedFieldGen

/-!
# Chain starts of a leaf group as a polynomial over the field of `P_F` elements (`RedField.lean`)

The scheme's numbers for `RedFieldGen`: prime `P_F`, points 1 to 88, 9 or 7 coefficients.
-/

namespace ShrincsGolfCandidate.S2795.Red

open OracleComp OracleSpec OracleComp.EvalDist

/-- A coefficient or a chain start. -/
abbrev Fe : Type := Fin P_F
/-- A chain of a leaf group: leaf modulo 4, chain. -/
abbrev GPt : Type := Fin 4 × Fin L_MAX

/-- The start as a chain node. -/
def feNode (a : Fe) : Node := BitVec.ofNat 129 a.val

theorem feNode_toNat (a : Fe) : (feNode a).toNat = a.val := by
  rw [feNode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a.isLt.trans (p_lt_chain.trans chainRadix_lt))]
theorem feNode_injective : Function.Injective feNode := fun a b h => Fin.ext (by rw [← feNode_toNat a, h, feNode_toNat])

/-- Evaluation point of a chain, between 1 and 88. -/
def ptNat (x : GPt) : Nat := L_MAX * x.1.val + x.2.val + 1

theorem points : Gen.Points P_F ptNat where
  lt x := by
    have h1 := x.1.isLt; have h2 := x.2.isLt
    have h3 : 89 < P_F := by decide +kernel
    refine lt_trans ?_ h3
    unfold ptNat; simp only [L_MAX] at h2 ⊢; omega
  inj x y h := by
    have h1 := x.2.isLt; have h2 := y.2.isLt
    unfold ptNat at h; simp only [L_MAX] at h h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Start of chain `x` for the coefficients `a`. -/
def startF {n : Nat} (a : Fin n → Fe) (x : GPt) : Fe := Gen.eval ptNat a x

theorem polyAt_eq (x : Nat) : ∀ cs, polyAt x cs = Gen.polyP P_F x cs
  | [] => rfl
  | c :: cs => by rw [polyAt, Gen.polyP, polyAt_eq x cs]

theorem coefsOf_eq : ∀ n X, coefsOf n X = List.ofFn fun j => (Gen.digits P_F n X j).val
  | 0, _ => rfl
  | n + 1, X => by
    rw [coefsOf, coefsOf_eq n, List.ofFn_succ]
    congr 1
    · simp only [Gen.digits, Fin.val_zero, pow_zero, Nat.div_one]
    · congr 1; funext j
      simp only [Gen.digits, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]

/-- **The scheme's start is `startF`** of the digits. -/
theorem startOf_coefsOf (n X lf : Nat) (c : Fin L_MAX) :
    startOf (coefsOf n X) lf c.val = feNode (startF (Gen.digits P_F n X) (⟨lf % 4, Nat.mod_lt _ (by decide)⟩, c)) := by
  rw [coefsOf_eq, startOf, polyAt_eq]; rfl

/-- **Interpolation**: at any `n` different chains of a group, coefficients to starts is a bijection. -/
theorem start_wise {n : Nat} (x : Fin n → GPt) (hx : Function.Injective x) :
    Function.Bijective (fun (a : Fin n → Fe) i => startF a (x i)) := Gen.wise points x hx

/-- Coefficients with given starts at the chains `x`. -/
noncomputable def interp {n : Nat} (x : Fin n → GPt) (hx : Function.Injective x) : (Fin n → Fe) ≃ (Fin n → Fe) := Gen.interp points x hx

theorem start_interp {n : Nat} (x : Fin n → GPt) (hx : Function.Injective x) (vals : Fin n → Fe) (i : Fin n) :
    startF (interp x hx vals) (x i) = vals i := Gen.eval_interp points x hx vals i

theorem interp_start {n : Nat} (x : Fin n → GPt) (hx : Function.Injective x) (a : Fin n → Fe) :
    interp x hx (fun i => startF a (x i)) = a := Gen.interp_eval points x hx a

/-- Every start of a group is fixed by the starts at `n` different chains. -/
theorem start_eq_interp {n : Nat} (x : Fin n → GPt) (hx : Function.Injective x) (a : Fin n → Fe) (c : GPt) :
    startF a c = startF (interp x hx fun i => startF a (x i)) c := by rw [interp_start]

/-- With `n - 1` of the `n` starts fixed, the start of a further chain is a bijective function of the remaining one. -/
theorem start_interp_update_bijective {n : Nat} (x : Fin n → GPt) (hx : Function.Injective x) (c : GPt) (hc : ∀ i, x i ≠ c)
    (i0 : Fin n) (vals : Fin n → Fe) : Function.Bijective fun u : Fe => startF (interp x hx (Function.update vals i0 u)) c :=
  Gen.eval_interp_update_bijective points x hx c hc i0 vals

/-- **Uniform coefficients give independent uniform starts** at any `n` different chains of a group. -/
theorem starts_uniform {n : Nat} (x : Fin n → GPt) (hx : Function.Injective x) :
    𝒮[(fun (a : Fin n → Fe) i => startF a (x i)) <$> ($ᵗ (Fin n → Fe))] = 𝒮[$ᵗ (Fin n → Fe)] := Gen.starts_uniform points x hx

end ShrincsGolfCandidate.S2795.Red
