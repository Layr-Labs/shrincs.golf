import ShrincsGolfCandidate.RhoB2.CheckQ.Defs
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_0_9
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_10_13
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q14
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q15
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q16
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q17
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q18
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q19
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q20
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q21
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q22
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q23
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q24
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q25
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q26
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q27
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q28
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q29
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q30
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q31
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q32
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q33
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q34
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q35
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q36
import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q37

namespace ShrincsGolfCandidate.RhoB2.CheckQ

theorem checkQ_le37 {q : Nat} (hq : q ≤ 37) : checkQ q = true := by
  rcases (by omega : q ≤ 9 ∨ (10 ≤ q ∧ q ≤ 13) ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 ∨ q = 25 ∨ q = 26 ∨ q = 27 ∨ q = 28 ∨ q = 29 ∨ q = 30 ∨ q = 31 ∨ q = 32 ∨ q = 33 ∨ q = 34 ∨ q = 35 ∨ q = 36 ∨ q = 37) with
    h0 | ⟨h10, h13⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkQ_0_9 h0
  · exact checkQ_10_13 h10 h13
  · exact checkQ_14
  · exact checkQ_15
  · exact checkQ_16
  · exact checkQ_17
  · exact checkQ_18
  · exact checkQ_19
  · exact checkQ_20
  · exact checkQ_21
  · exact checkQ_22
  · exact checkQ_23
  · exact checkQ_24
  · exact checkQ_25
  · exact checkQ_26
  · exact checkQ_27
  · exact checkQ_28
  · exact checkQ_29
  · exact checkQ_30
  · exact checkQ_31
  · exact checkQ_32
  · exact checkQ_33
  · exact checkQ_34
  · exact checkQ_35
  · exact checkQ_36
  · exact checkQ_37

end ShrincsGolfCandidate.RhoB2.CheckQ
