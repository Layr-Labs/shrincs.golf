import ShrincsGolfCandidate.S2795.RedProjGame
import ShrincsGolfCandidate.S2795.RedProjHalf
import ShrincsGolfCandidate.S2795.RedFail
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Security
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv Core emptyCore ind ind_of ind_of_not probEvent_eq_ev_ind)
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram extend tableDraw)
open ShrincsGolfCandidate.S2795.Cost (detGameO detBadH r97Cost detGame_eq_detGameO)
open scoped ENNReal
set_option exponentiation.threshold 1000
namespace Proj
structure PEnv where
  w : Plant
  raw : CtrTab
  g : Hash
  fib : FibTab
  tp : Tape
noncomputable def PEnv.P (e : PEnv) : Prm Salt GoodDigest := decPrm (dK e.w e.raw)
noncomputable def PEnv.A (adv : Adversary Sizes95) (e : PEnv) : Adv Salt Message GoodDigest := player e.w e.raw e.g e.fib e.tp (prog adv e.w) 0 ⟨[], [], []⟩
noncomputable def penv (D : Finset Query) (adv : Adversary Sizes95) : ProbComp PEnv := do
  let w ← $ᵗ Plant
  let raw ← $ᵗ CtrTab
  let g ← tableDraw D
  let fib ← SF (dK w raw)
  let tp ← TS (cb (prog adv w))
  return ⟨w, raw, extend D ∅ g, fib, tp⟩
theorem exists_union {X : Type} [Finite X] (f : X → Finset Query) : ∃ D : Finset Query, ∀ x, f x ⊆ D := by
  classical
  let _ : Fintype X := Fintype.ofFinite _
  exact ⟨Finset.univ.biUnion f, fun x => Finset.subset_biUnion_of_mem f (Finset.mem_univ x)⟩
def StruckBill : Prop := ∀ (adv : Adversary Sizes95) (Q : ℕ), Q ≤ 2 ^ 127 → Pr[fun x => Struck x.1 x.2.1 x.2.2 | detExp Q adv] ≤
  cE * expectedValue (detExp Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞)) + Q * (cE * expectedValue (detExp Q adv) fun x => surcharge x.2.2.sd)
end Proj
end ShrincsGolfCandidate.S2795.Security
