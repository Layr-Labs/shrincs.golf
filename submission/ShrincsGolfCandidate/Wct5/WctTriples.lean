import ShrincsGolfCandidate.Wct5.WctTripleTotals
import ShrincsGolfCandidate.Wct5.WctTripleShapes
import ShrincsGolfCandidate.Wct5.WctTripleInclusion

namespace ShrincsGolfCandidate.Wct5.WctTriples

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

/-! ### 8. Public Exported Theorems for Shape A and Shape B -/

set_option maxRecDepth 14000
attribute [local irreducible] validWctGen wctUnrankA wctUnrankB ECard

private theorem sum_eq_wctSumA (u : Fin 4 → Fin 32) : (∑ i : Fin 4, (u i).val) = wctSumA u := by
  unfold wctSumA; exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)

private theorem sum_eq_wctSumB (u : Fin 5 → Fin 24) : (∑ i : Fin 5, (u i).val) = wctSumB u := by
  unfold wctSumB; exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)

private theorem numericIEA (f : Nat → Nat) (h0 : f 0 = 2584890367424) (h1 : f 1 = 821186789803) (h2 : f 2 = 154117336406) (h3 : f 3 = 7750240849) (h4 : f 4 = 0) :
    (∑ k ∈ Finset.range (4+1), (Nat.choose 4 k : Int) * ((-1 : Int)^k * (f k : Int))) = 193846263252 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h0, h1, h2, h3, h4]
  decide

theorem card_wctADomTriples :
    (∑ t1 ∈ validWctGen 4 32 WCT_VC_A, ∑ t2 ∈ validWctGen 4 32 WCT_VC_A,
      ((validWctGen 4 32 WCT_VC_A).filter fun t3 =>
        ∀ i : Fin 4, (t3 i).val ≤ max (t1 i).val (t2 i).val).card) =
      WCT_TRIPLES_A := by
  apply Nat.cast_injective (R := Int)
  exact (card_domTriples_eq_ie 4 32 WCT_VC_A).trans
    (numericIEA (ECard 4 WCT_WC_A WCT_VC_A)
      ((ECardA_eq_EAVal 0 (by decide)).trans eval_EA0)
      ((ECardA_eq_EAVal 1 (by decide)).trans eval_EA1)
      ((ECardA_eq_EAVal 2 (by decide)).trans eval_EA2)
      (ECardA_3_eq_E3AFast.trans eval_E3AFast)
      (ECard_L_eq_zero 4 WCT_WC_A WCT_VC_A (by decide)))

private theorem triple_image_bound {R T : Type} [Fintype R] [DecidableEq T] (valid : Finset T)
    (f : R → T) (mem : ∀ r, f r ∈ valid) (inj : Function.Injective f)
    (rel : T → T → T → Prop) [∀ a b, DecidablePred (rel a b)] :
    (∑ r : R, ∑ s : R, (Finset.univ.filter fun t : R => rel (f r) (f s) (f t)).card) ≤
    ∑ a ∈ valid, ∑ b ∈ valid, (valid.filter (rel a b)).card := by
  have hi : Finset.univ.image f ⊆ valid := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨r,_,rfl⟩; exact mem r
  calc
    _ ≤ ∑ r : R, ∑ s : R, (valid.filter (rel (f r) (f s))).card := by
      apply Finset.sum_le_sum; intro r _
      apply Finset.sum_le_sum; intro s _
      apply Finset.card_le_card_of_injOn f
      · intro t ht
        exact Finset.mem_filter.mpr ⟨mem t,(Finset.mem_filter.mp ht).2⟩
      · intro a _ b _ h; exact inj h
    _ = ∑ a ∈ Finset.univ.image f, ∑ b ∈ Finset.univ.image f,
        (valid.filter (rel a b)).card := by
      rw [Finset.sum_image (fun a _ b _ h => inj h)]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_image (fun a _ b _ h => inj h)]
    _ ≤ _ :=
      (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset hi).trans
        (Finset.sum_le_sum_of_subset hi)

theorem card_wctUnrankADomTriples_le :
    (∑ r1 : Fin WCT_M_A, ∑ r2 : Fin WCT_M_A,
      (Finset.univ.filter fun r3 : Fin WCT_M_A =>
        ∀ i : Fin 4, (wctUnrankA r3 i).val ≤ max (wctUnrankA r1 i).val (wctUnrankA r2 i).val).card) ≤
      WCT_TRIPLES_A := by
  have ok (r : Fin WCT_M_A) : wctUnrankA r ∈ validWctGen 4 32 WCT_VC_A :=
    (@mem_validWctGen 4 32 WCT_VC_A (wctUnrankA r)).mpr
      ((sum_eq_wctSumA (wctUnrankA r)).trans (wctUnrankA_sum r))
  exact (triple_image_bound (validWctGen 4 32 WCT_VC_A) wctUnrankA ok wctUnrankA_inj
    (fun a b c => ∀ i : Fin 4, (c i).val ≤ max (a i).val (b i).val)).trans_eq card_wctADomTriples

private theorem numericIEB (f : Nat → Nat) (h0 : f 0 = 429104659408776) (h1 : f 1 = 133541171051561) (h2 : f 2 = 28375639389253) (h3 : f 3 = 2941599196497) (h4 : f 4 = 63819146313) (h5 : f 5 = 0) :
    (∑ k ∈ Finset.range (5+1), (Nat.choose 5 k : Int) * ((-1 : Int)^k * (f k : Int))) = 16058301810096 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h0, h1, h2, h3, h4, h5]
  decide

theorem card_wctBDomTriples :
    (∑ t1 ∈ validWctGen 5 24 WCT_VC_B, ∑ t2 ∈ validWctGen 5 24 WCT_VC_B,
      ((validWctGen 5 24 WCT_VC_B).filter fun t3 =>
        ∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val).card) =
      WCT_TRIPLES_B := by
  apply Nat.cast_injective (R := Int)
  exact (card_domTriples_eq_ie 5 24 WCT_VC_B).trans
    (numericIEB (ECard 5 WCT_WC_B WCT_VC_B)
      ((ECardB_eq_EBVal 0 (by decide)).trans eval_EB0)
      ((ECardB_eq_EBVal 1 (by decide)).trans eval_EB1)
      ((ECardB_eq_EBVal 2 (by decide)).trans eval_EB2)
      (ECardB_3_eq_E3BFast.trans eval_E3BFast)
      (ECardB_4_eq_E4BFast.trans eval_E4BFast)
      (ECard_L_eq_zero 5 WCT_WC_B WCT_VC_B (by decide)))

theorem card_wctUnrankBDomTriples_le :
    (∑ r1 : Fin WCT_M_B, ∑ r2 : Fin WCT_M_B,
      (Finset.univ.filter fun r3 : Fin WCT_M_B =>
        ∀ i : Fin 5, (wctUnrankB r3 i).val ≤ max (wctUnrankB r1 i).val (wctUnrankB r2 i).val).card) ≤
      WCT_TRIPLES_B := by
  have ok (r : Fin WCT_M_B) : wctUnrankB r ∈ validWctGen 5 24 WCT_VC_B :=
    (@mem_validWctGen 5 24 WCT_VC_B (wctUnrankB r)).mpr
      ((sum_eq_wctSumB (wctUnrankB r)).trans (wctUnrankB_sum r))
  exact (triple_image_bound (validWctGen 5 24 WCT_VC_B) wctUnrankB ok wctUnrankB_inj
    (fun a b c => ∀ i : Fin 5, (c i).val ≤ max (a i).val (b i).val)).trans_eq card_wctBDomTriples

end ShrincsGolfCandidate.Wct5.WctTriples
