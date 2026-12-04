/- The uniform-pair calculation follows the public V3 BgsOccupancy. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseFreshMass
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped BigOperators ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
set_option maxHeartbeats 240000
set_option maxRecDepth 7500

noncomputable local instance sampleFields : SampleableType Fields := SampleableType.ofFintype Fields

private theorem uniform_indicator {A : Type} [Fintype A] [SampleableType A]
    (P : A→Prop) [DecidablePred P] :
    Pr[P | $ᵗ A] = ENNReal.ofReal ((umean A (fun x=>if P x then 1 else 0) : ℚ) : ℝ) := by
  have mass : umean A (fun x=>if P x then 1 else 0)=
      ((Finset.univ.filter P).card:ℚ)/Fintype.card A := by
    simp only [umean,Finset.card_filter,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,
      div_eq_inv_mul]
  rw [probEvent_uniformSample,mass]
  by_cases hc:Fintype.card A=0
  · have empty : (Finset.univ.filter P).card=0:=
      Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans (by simpa using hc.le))
    simp [hc,empty]
  · push_cast
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hc)]
    simp

private theorem prob_sample_pair {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] [DecidableEq α] [DecidableEq β] (p : α × β → Prop) [DecidablePred p] :
    Pr[p | do let a ← $ᵗ α; let b ← $ᵗ β; pure (a,b)] = Pr[p | $ᵗ (α × β)] := by
  rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite]
  apply tsum_congr
  intro ⟨a,b⟩
  have hp (u : α) (v : β) :
      Pr[= (a,b) | (pure (u,v) : ProbComp (α × β))] =
        if u = a then (if v = b then 1 else 0) else 0 := by
    rw [probOutput_pure]
    by_cases ha : u = a <;> by_cases hb : v = b <;>
      simp [Prod.mk.injEq, ha, hb, Ne.symm]
  congr 1
  simp_rw [probOutput_bind_eq_tsum, hp, probOutput_uniformSample, mul_ite, mul_one, mul_zero]
  have hi (u : α) : (∑' v : β, if u = a then if v = b then (↑(Fintype.card β) : ENNReal)⁻¹ else 0 else 0)
      = if u = a then (↑(Fintype.card β) : ENNReal)⁻¹ else 0 := by
    by_cases h : u = a <;> simp [h]
  simp_rw [hi, mul_ite, mul_zero]
  rw [tsum_ite_eq]
  rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv] <;> simp


private theorem rate_cast : ENNReal.ofReal ((1/2^128:ℚ):ℝ)=V3.BlindCore.risk := by
  change _=((2:ENNReal)^128)⁻¹
  push_cast
  rw [one_div,ENNReal.ofReal_inv_of_pos (by positivity)]
  simp

theorem fresh_uniform :
    Pr[fun v : (Fin life→Fields) × BitVec 256=>paid v.1 v.2 |
      do let history← $ᵗ (Fin life→Fields);let x← $ᵗ (BitVec 256);pure (history,x)]
      ≤ V3.BlindCore.risk := by
  rw [prob_sample_pair,uniform_indicator,←rate_cast]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast (show umean ((Fin life→Fields) × BitVec 256)
    (fun p=>if paid p.1 p.2 then (1:ℚ) else 0) ≤ 1/2^128 from
      (umean_equiv (Equiv.prodComm (Fin life→Fields) (BitVec 256))
        (fun p=>if paid p.2 p.1 then (1:ℚ) else 0)).le.trans raw_uniform_price)

noncomputable def freshDensity (prior : Fin life→Fields) : ENNReal :=
  Pr[fun y : BitVec 256=>paid prior y | $ᵗ BitVec 256]

theorem fresh_density : expectedValue ($ᵗ (Fin life→Fields)) freshDensity ≤ V3.BlindCore.risk := by
  have all:=fresh_uniform
  rw [probEvent_bind_eq_expectedValue] at all
  apply le_trans _ all
  apply expectedValue_mono
  intro history
  rw [show (do let x← $ᵗ (BitVec 256);pure (history,x))=
    (fun x=>(history,x)) <$> ($ᵗ (BitVec 256)) by simp [map_eq_bind_pure_comp],probEvent_map]
  exact le_rfl

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.fresh_density
