import ShrincsGolfCandidate.Match.CodeWP26b2
import ShrincsGolfCandidate.Match.CodeWP26bj
import ShrincsGolfCandidate.Match.CodeWP26bk
import ShrincsGolfCandidate.Match.CodeWSplitLo
/-! Masked lower-score fractional path bound: load 26, K=38 (reuses cached MB26, KB26, JB26). -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def NB26Lo : List (List (List ℕ)) := ck3W% 26 16100 (rk1 1 313 50 26 KB26 (maskLo3 313 38 MB26) (pk3b 26 16100))
theorem NB26Lor : rk1 1 313 50 26 KB26 (maskLo3 313 38 MB26) (fun R => bN (eq3 R NB26Lo)) = 1 := by decide +kernel
theorem NB26Loa : At1Lo 26 38 NB26Lo := by
  obtain ⟨V', a, b⟩ := r1Lo_ok (q := 26) (K := 38) (by decide) (by decide) MB26a
  have h1 := run1_cut KB26c NB26Lor
  rw [ot1.2.1, ot1.2.2] at b
  rw [b] at h1
  rwa [eq3_ok (bN_ok h1)] at a
theorem cLo26 : rk0 1 313 50 26 JB26 NB26Lo (cmpFracLo 26 16 1 7 8 64 42 428578327 [1, 1, 2, 4, 7, 11, 17, 25]) = 1 := by decide +kernel
theorem lo16_26 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 26 →
    MBFLo I 38 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((428578327 : ℚ) / 2 ^ 165) :=
  ld1FracLo (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) NB26Loa ot0.2 (run0_cut JB26c cLo26)
end PWE
