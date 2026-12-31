import ShrincsGolfCandidate.S2795.RedFieldPrime
import ShrincsGolfCandidate.S2795.RedFieldGen
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open OracleComp OracleSpec OracleComp.EvalDist
abbrev Fe : Type := Fin P_F
abbrev GPt : Type := Fin 4 × Fin L_MAX
def feNode (a : Fe) : Node := BitVec.ofNat 129 a.val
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
def startF {n : Nat} (a : Fin n → Fe) (x : GPt) : Fe := Gen.eval ptNat a x
noncomputable def interp {n : Nat} (x : Fin n → GPt) (hx : Function.Injective x) : (Fin n → Fe) ≃ (Fin n → Fe) := Gen.interp points x hx
end ShrincsGolfCandidate.S2795.Red
