import ShrincsGolfCandidate.ShrincsSecurityStatePaths
import ShrincsGolfCandidate.ShrincsSecurityExposureInterface
/-! Successful cutoff paths whose flags stay clear admit the stronger pointwise good-step relation. -/
namespace ShrincsGolfCandidate.ShrincsSecurityGoodPath
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityStatePaths
open ShrincsSecurityTrustedFamilies (Only)
set_option backward.isDefEq.respectTransparency false
variable {ι σ α : Type} {spec : OracleSpec ι}

theorem end_bad (R : Step spec σ) (bad : σ → Prop) (permitted : ι → Prop) (sticky : ∀ q s y t, permitted q → R q s y t → bad s → bad t)
    (p : OracleComp spec α) (hp : Only permitted p) (s t : σ) (x : α) (h : Path R p s x t) : bad s → bad t := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure v => obtain ⟨_,rfl⟩ := h; exact id
  | query_bind q k ih => obtain ⟨y,m,atQ,last⟩ := h; intro b; exact ih y (hp.2 y) m last (sticky q s y m hp.1 atQ b)

theorem restrict (R T : Step spec σ) (bad ok : σ → Prop) (permitted : ι → Prop)
    (sticky : ∀ q s y t, permitted q → R q s y t → bad s → bad t)
    (one : ∀ q s y t, permitted q → ok s → R q s y t → ¬bad t → ok t ∧ T q s y t)
    (p : OracleComp spec α) (hp : Only permitted p) (s t : σ) (x : α) (h : Path R p s x t) (hs : ok s) (done_ : ¬bad t) : Path T p s x t ∧ ok t := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure v => obtain ⟨rfl,rfl⟩ := h; exact ⟨⟨rfl,rfl⟩,hs⟩
  | query_bind q k ih =>
    obtain ⟨y,m,atQ,last⟩ := h
    have safe : ¬bad m := fun b => done_ (end_bad R bad permitted sticky (k y) (hp.2 y) m t x last b)
    obtain ⟨hm,hr⟩ := one q s y m hp.1 hs atQ safe
    obtain ⟨tail,ht⟩ := ih y (hp.2 y) m last hm
    exact ⟨⟨y,m,hr,tail⟩,ht⟩
end ShrincsGolfCandidate.ShrincsSecurityGoodPath
#print axioms ShrincsGolfCandidate.ShrincsSecurityGoodPath.restrict
