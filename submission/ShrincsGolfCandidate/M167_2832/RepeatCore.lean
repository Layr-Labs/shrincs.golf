-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.EvalDist.Expectation

namespace ShrincsGolfCandidate.M167_2832.RepeatCore

open OracleComp OracleSpec OracleComp.EvalDist
open scoped BigOperators ENNReal

variable {X : Type} [Fintype X] [DecidableEq X]

abbrev Mid (X : Type) := ℕ → X → Option X

def endOf (c : Mid X) : ℕ → X → ℕ × X
  | 0, x => (0, x)
  | r + 1, x => match c r x with
    | none => (r + 1, x)
    | some y => endOf c r y

def upd (c : Mid X) (r : ℕ) (x y : X) : Mid X :=
  Function.update c r (Function.update (c r) x (some y))

noncomputable def wt (T : Finset X) (d : ℕ → ℝ≥0∞) (p : ℕ × X) : ℝ≥0∞ :=
  if p.1 = 0 then (if p.2 ∈ T then 1 else 0) else d p.1

noncomputable def avg (g : X → ℝ≥0∞) : ℝ≥0∞ := (Fintype.card X : ℝ≥0∞)⁻¹ * ∑ y, g y

omit [DecidableEq X] in
theorem avg_mono {f g : X → ℝ≥0∞} (h : ∀ y, f y ≤ g y) : avg f ≤ avg g :=
  mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ => h y)

structure Params (X : Type) where
  n : ℕ
  T : Finset X
  hon : ℕ → X
  μ : ℝ≥0∞
  η : ℝ≥0∞
  B : ℝ≥0∞
  K : ℕ
  K₂ : ℕ

structure Params.Ok (P : Params X) : Prop where
  hT : (P.T.card : ℝ≥0∞) ≤ (P.n + 1 : ℕ) * P.μ * Fintype.card X
  hB : (P.n + 1 : ℕ) * P.μ + (P.n + 1 : ℕ) * P.η ≤ P.B
  hη : 1 + P.B + P.K + P.K₂ * P.B ≤ P.η * Fintype.card X
  hK : P.K ≠ 0
  hK₂ : P.K₂ ≠ 0

namespace Params
variable (P : Params X)

noncomputable def dep (r : ℕ) : ℝ≥0∞ := (P.n + 1 - r : ℕ) * P.μ
noncomputable def hitDep (r : ℕ) : ℝ≥0∞ := (P.n + 1 : ℕ) * P.μ + r * P.η

noncomputable def keys (c : Mid X) : Finset (ℕ × X) := by
  classical exact (Finset.range P.n ×ˢ Finset.univ).filter fun p => c p.1 p.2 ≠ none ∧ p.2 ≠ P.hon p.1

noncomputable def mainPot (S : Finset X) (c : Mid X) : ℝ≥0∞ :=
  ∑ p ∈ S.image (endOf c P.n), wt P.T P.dep p

noncomputable def ledger (c : Mid X) : ℝ≥0∞ :=
  ∑ p ∈ P.keys c, (wt P.T P.hitDep (endOf c (p.1 + 1) p.2) * (P.K : ℝ≥0∞)⁻¹ + (P.K₂ : ℝ≥0∞)⁻¹)

noncomputable def Phi (S : Finset X) (c : Mid X) : ℝ≥0∞ := min 1 (P.mainPot S c + P.ledger c)

noncomputable def eps : ℝ≥0∞ := P.η + (P.B * (P.K : ℝ≥0∞)⁻¹ + (P.K₂ : ℝ≥0∞)⁻¹)
noncomputable def charge : ℝ≥0∞ := P.μ + P.eps

variable {P}

theorem hits_le {c : Mid X} (hP : P.Ok) (hL : P.ledger c ≤ 1) :
    ∑ p ∈ P.keys c, wt P.T (fun _ => 0) (endOf c (p.1 + 1) p.2) ≤ P.K := by
  have h : (∑ p ∈ P.keys c, wt P.T (fun _ => 0) (endOf c (p.1 + 1) p.2)) * (P.K : ℝ≥0∞)⁻¹ ≤ 1 := by
    refine le_trans ?_ hL
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => le_trans (mul_le_mul' ?_ le_rfl) le_self_add
    unfold wt; split_ifs <;> simp
  rw [← div_eq_mul_inv] at h
  simpa using (ENNReal.div_le_iff (by simpa using hP.hK) (by simp)).mp h

end Params

variable {A : Type} [DecidableEq A] [SampleableType X]

abbrev RSpec (A X : Type) (n : ℕ) : OracleSpec (A ⊕ (Fin n × X)) := fun _ => X

structure GSt (A X : Type) where
  fst : A → Option X
  mid : Mid X

noncomputable def GSt.ans (a₀ : A) (st : GSt A X) : Finset X := by
  classical exact Finset.univ.filter fun x => ∃ a, a ≠ a₀ ∧ st.fst a = some x

noncomputable def step {n : ℕ} (st : GSt A X) : A ⊕ (Fin n × X) → ProbComp (X × GSt A X × ℕ)
  | .inl a => match st.fst a with
    | some y => pure (y, st, 0)
    | none => ($ᵗ X : ProbComp X) >>= fun y => pure (y, ⟨Function.update st.fst a (some y), st.mid⟩, 1)
  | .inr (r, x) => match st.mid r x with
    | some y => pure (y, st, 0)
    | none => ($ᵗ X : ProbComp X) >>= fun y => pure (y, ⟨st.fst, upd st.mid r x y⟩, 1)

noncomputable def run {n : ℕ} {α : Type} :
    OracleComp (RSpec A X n) α → GSt A X → ProbComp (α × GSt A X × ℕ) :=
  OracleComp.construct
    (fun a st => pure (a, st, 0))
    (fun q _ recur st => step st q >>= fun u => recur u.1 u.2.1 >>= fun v => pure (v.1, v.2.1, u.2.2 + v.2.2))

omit [Fintype X] in
theorem run_pure {n : ℕ} {α : Type} (a : α) (st : GSt A X) :
    run (n := n) (pure a) st = pure (a, st, 0) := rfl

def initSt (a₀ : A) (h : X) (hon hout : ℕ → X) : GSt A X where
  fst := Function.update (fun _ => none) a₀ (some h)
  mid := fun r x => if x = hon r then some (hout r) else none

end ShrincsGolfCandidate.M167_2832.RepeatCore
