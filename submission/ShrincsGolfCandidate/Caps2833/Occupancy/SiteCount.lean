import ShrincsGolfCandidate.Caps2833.Occupancy.Mixture
import ShrincsGolfCandidate.Caps2833.Occupancy.CDFCore
import ShrincsGolfCandidate.Caps2833.Semantics.Fiber

set_option Elab.async false

namespace F5Caps2833.Occupancy
open F5Caps2833.Address F5Caps2833.PositionMass F5Caps2833.WeightedMass
open F5Caps2839.BiasedLaw
open ShrincsGolfCandidate.F5_2871.OccNumeric
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Classical

/-- Each physical site atom fixes 65 selector bits. The other 191 raw bits are free. -/
abbrev Tail := Fin (2^191)
abbrev Accepted := (Σ p : Position, Gated p) × Tail

def fromSite (p : Position) (x : Accepted) : Prop := x.1.1=p
instance (p : Position) : DecidablePred (fromSite p) := fun _=>inferInstanceAs (Decidable (_=_))

theorem sum_sites (x y : ℚ) :
   (∑ p : Position, if deep p then x else y) = 66571993088*x+104152956928*y := by
  rw [Fintype.sum_prod_type]
  have inner (z : ℚ) : (∑ _ : Fin 536870912, z)=(536870912:ℚ)*z := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; rfl
  change (∑ i : Fin 318, ∑ _ : Fin 536870912, (if i.val<124 then x else y))=_
  simp only [inner]
  let S := (Finset.univ : Finset (Fin 318)).filter (fun i => i.val<124)
  have hc : S.card=124 := by decide +kernel
  have hc' : Sᶜ.card=194 := by rw [Finset.card_compl,hc,Fintype.card_fin]
  rw [←Finset.sum_add_sum_compl S]
  have yes (i : Fin 318) (hi : i ∈ S) : i.val<124 := (Finset.mem_filter.mp hi).2
  have no (i : Fin 318) (hi : i ∈ Sᶜ) : ¬ i.val<124 := by
    intro h; exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hl : (∑ i ∈ S, (536870912:ℚ)*(if i.val<124 then x else y)) = S.card • ((536870912:ℚ)*x) := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [if_pos (yes i hi)]),Finset.sum_const]
  have hr : (∑ i ∈ Sᶜ, (536870912:ℚ)*(if i.val<124 then x else y)) = Sᶜ.card • ((536870912:ℚ)*y) := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [if_neg (no i hi)]),Finset.sum_const]
  rw [hl,hr,hc,hc',nsmul_eq_mul,nsmul_eq_mul]
  ring

end
end F5Caps2833.Occupancy
