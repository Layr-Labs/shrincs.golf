import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.Machine.SparseAttempt
import ShrincsGolfCandidate.Match.Machine.HtBgs

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2769.Machine.Retry.Lookup (ATT_K ATT_B ATT_P)

/-- Own cycles, pack allowance and blocks of one attempt: `htSign_spec` with FTS-G's cold `bgs_sign`. -/
abbrev SG_K : Nat := ATT_K (FtsSignP.BG_OWN_H + BG_BL)
abbrev SG_P : Nat := ATT_P
abbrev SG_B : Nat := ATT_B BG_BL

set_option maxRecDepth 100000 in
theorem sign_steps_lim : 6_000_000 + SIGN_STEPS SG_K SG_P SG_B + 25 ≤ CYCLE_LIMIT := by decide +kernel

theorem sign_all_of (hc : 6_000_000 + SIGN_CYC SG_K SG_P SG_B + 24 + 1 < CYCLE_LIMIT) :
    ProgOkP layout69 emuImages69 .sign :=
  emu_sign_ok sparseTree_spec (htSign_spec HtS.Offer.coldBgs) sign_steps_lim hc

end ShrincsGolfCandidate.S2769.Machine
