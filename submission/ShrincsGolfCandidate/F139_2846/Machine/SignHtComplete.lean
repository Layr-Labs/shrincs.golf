import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteLeaves
import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTables
import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTree
import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteSchedule

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtComplete

theorem outer_subroutines : SignHtCompleteSchedule.Subroutines :=
  ⟨prepare_factorials, wots_leaf, unrank_wots, wots_prefix, xmss_sign_tree⟩

theorem ht_run_spec : SignGlue.HtRunSpec :=
  SignHtCompleteSchedule.ht_run_spec outer_subroutines

end ShrincsGolfCandidate.F139_2846.Machine.SignHtComplete
