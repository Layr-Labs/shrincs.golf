import ShrincsGolfCandidate.ShrincsSecurityBlindStep
/-! Every nonflagged selective step keeps the oracle state's two label
records in agreement and its memoized residual responses valid. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindCoherence
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityBlindCoupling
open ShrincsSecurityBlindFixed (project warm)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityDisclosureReceipt (Answer)
open ShrincsSecurityExposure (Exposed)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem step (g hi : Half) (f : Answer) (key : SecretKey) (q : Exposed.Domain) (hq : ShrincsSecurityExposureInterface.accessible q)
    (s : BlindState) (hs : Coherent g f s) (x : Exposed.Range q × BlindState) (hx : x ∈ support ((full g hi f key q).run s)) (good : x.2.2.2=false) :
    s.2.2=false ∧ Coherent g f x.2 := by
  have l := ShrincsSecurityBlindStep.one g hi f key q hq (project s.1) s ⟨rfl,hs⟩
  have b := ShrincsSecurityCoupledKernel.event (agrees g f) bad l (fun _ => True) (fun z => bad z.2 ∨ Coherent g f z.2)
    (fun _ hb => Or.inl hb) (fun _ _ _ h _ => Or.inr h.2)
  have all : Pr[fun z => bad z.2 ∨ Coherent g f z.2 | (full g hi f key q).run s]=1 := by
    apply le_antisymm probEvent_le_one; exact (show Pr[fun _ => True | (honest (warm g hi f) key q).run (project s.1)]=1 by simp) ▸ b
  have he := (probEvent_eq_one_iff.mp all).2 x hx
  constructor
  · cases hold : s.2.2 <;> first | rfl | exact (Bool.noConfusion (good.symm.trans (ShrincsSecurityBlindCoupling.sticky g hi f key q s hold x hx)))
  · exact he.resolve_left (fun hb => Bool.noConfusion (good.symm.trans hb))

end ShrincsGolfCandidate.ShrincsSecurityBlindCoherence
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindCoherence.step
