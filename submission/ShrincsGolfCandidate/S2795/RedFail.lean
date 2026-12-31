import ShrincsGolfCandidate.S2795.BudFLeaf
import ShrincsGolfCandidate.S2795.RedSignPlant
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.BudF ShrincsGolfCandidate.S2795.Transfer ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2795.Security (FailLaw alive leafOf pLeaf ofQ)
open scoped BigOperators ENNReal
attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeLeaf
def LeafFail (raw : CtrTab) (w : WotsLeaf) : Prop := searchRaw w.l.val (fun c => raw w (ctrN c)) = none
def failsOf (raw : CtrTab) : Set (Fin 4 × Nat) := {x | ∃ w, key w = x ∧ LeafFail raw w}
def ctrPlaces (w : WotsLeaf) : List (WotsLeaf × CtrN) := (List.range' 0 (htMaxCtr w.l.val)).map fun c => (w, ctrN c)
def MissAt (g : WotsLeaf × CtrN → BitVec 256) (w : WotsLeaf) : Prop := Miss (dec0 w.l.val) (skipOK w.l.val) SKIP_K ((ctrPlaces w).map g)
theorem FailLaw.next {α Env : Type} {σ : ProbComp α} {τ : α → ProbComp Env} {f : α → Set (Fin 4 × Nat)} {fails : Env → Set (Fin 4 × Nat)}
    (h : FailLaw σ f) (hf : ∀ a, ∀ e ∈ support (τ a), fails e = f a) : FailLaw (σ >>= τ) fails := fun F =>
  (probEvent_bind_le_probEvent fun a _ hn => probEvent_eq_zero fun e he hg => hn fun x hx => hf a e he ▸ hg x hx).trans (h F)
structure PlantEnv (D : Finset Query) where
  w : Plant
  pa : PrfTab
  pm : MsgTab
  raw : CtrTab
  g : D → BitVec 256
noncomputable def plantEnv (D : Finset Query) : ProbComp (PlantEnv D) := do
  let w ← $ᵗ Plant
  let pa ← prfGiven w
  let pm ← $ᵗ MsgTab
  let raw ← $ᵗ CtrTab
  let g ← tableDraw D
  return ⟨w, pa, pm, raw, g⟩
end ShrincsGolfCandidate.S2795.Red
