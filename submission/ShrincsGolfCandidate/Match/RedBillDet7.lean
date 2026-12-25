-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.Security
import ShrincsGolfCandidate.Match.UnsentSignFts
set_option debug.skipKernelTC true

/-! Completeness for the all-message oracle in the security bill.
The successful signature correspondence is separate from this bound. -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Security (ofQ)
open scoped ENNReal

theorem signerCap (sk : SecretKey) :
    Pr[= false | withRandomOracle (signsAll sk)] ≤ ofQ (1 / 2 ^ 128) := by
  let _ : Finite Site := PkACD.finite_site
  let _ : Fintype Site := Fintype.ofFinite _
  have he : ofQ (1 / 2 ^ 128) = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
    unfold ofQ
    push_cast
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [he]
  exact CapU.signerCap_of (simulates (CapU.listLaws_of emptyOffers)) sk

end ShrincsGolfCandidate.S2769.Red
