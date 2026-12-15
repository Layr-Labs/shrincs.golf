import ShrincsGolfCandidate.Match.Machine.HtSign
import ShrincsGolfCandidate.Match.Machine.SgNatFts

set_option Elab.async false

/-! # `ColdBgsSpec` from FTS-G's `hyb_bgs_sign` (HTA, PR 898 port) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS.Offer

open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.FtsSignP (BG_OWN_H)

theorem coldBgs : ColdBgsSpec (BG_OWN_H + BG_BL) BG_BL :=
  fun s seed gd sib m hpc ro ms dg sd ub up st hi =>
    (SgNatFts.hyb_bgs_sign s seed gd sib m hpc ro ms dg sd ub up st hi).conseq le_rfl
      fun _ _ _ ⟨h1, h2, h3⟩ _ => ⟨⟨h1, h3⟩, by have := h2.1; omega, h2.2⟩

end ShrincsGolfCandidate.S2769.Machine.HtS.Offer
