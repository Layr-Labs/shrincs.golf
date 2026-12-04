import ShrincsGolf
import ShrincsGolfCandidate.V3.NumericBounds

namespace ShrincsGolfCandidate.V3.CompactPrefix

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators

/-- Minimal four-coordinate witnesses for a sum of at least sixteen. -/
abbrev Composition := (a : Fin 17) × (b : Fin (17 - a.val)) × Fin (17 - a.val - b.val)

def chunks (v : Composition) : Fin 4 → Nat :=
  ![v.1.val, v.2.1.val, v.2.2.val, 16 - v.1.val - v.2.1.val - v.2.2.val]

theorem sum_chunks (v : Composition) : ∑ i, chunks v i = 16 := by
  have ha := v.1.isLt
  have hb := v.2.1.isLt
  have hc := v.2.2.isLt
  simp [chunks, Fin.sum_univ_succ]
  omega

theorem witness (v : Fin 4 → Nat) (h : 16 ≤ ∑ i, v i) :
    ∃ w : Composition, ∀ i, chunks w i ≤ v i := by
  let a := min 16 (v 0)
  let b := min (16-a) (v 1)
  let c := min (16-a-b) (v 2)
  let w : Composition := ⟨⟨a, by dsimp [a]; omega⟩, ⟨b, by dsimp [a,b]; omega⟩,
    ⟨c, by dsimp [a,b,c]; omega⟩⟩
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  change 16 ≤ v 0 + (v 1 + (v 2 + v 3)) at h
  refine ⟨w, ?_⟩
  intro i
  fin_cases i <;> simp [chunks,w,a,b,c]
  omega

theorem composition_card : Fintype.card Composition = 969 := by
  simp only [Composition, Fintype.card_sigma, Fintype.card_fin]
  decide

/-- Independent rejection probabilities for heterogeneous coordinates of a finite uniform table. -/
theorem uniform_all {ι : Type} [Fintype ι] [DecidableEq ι] [SampleableType (ι → BitVec 256)]
    (r : ι → BitVec 256 → Prop) :
    Pr[fun f : ι → BitVec 256 => ∀ i, r i (f i) | ($ᵗ (ι → BitVec 256))] =
      ∏ i, Pr[r i | ($ᵗ BitVec 256)] := by
  classical
  let e : {f : ι → BitVec 256 // ∀ i, r i (f i)} ≃ ((i : ι) → {x : BitVec 256 // r i x}) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
     by intro _; rfl, by intro _; rfl⟩
  simp only [probEvent_uniformSample, ← Fintype.card_subtype, Fintype.card_congr e,
    Fintype.card_pi, Nat.cast_prod]
  symm
  apply ENNReal.prod_div_distrib
  intro i _ j _ _
  exact Or.inr (by finiteness)

end ShrincsGolfCandidate.V3.CompactPrefix
