import ShrincsGolfCandidate.Match.CodeWP25b1
import ShrincsGolfCandidate.Match.CodeWP25bj
import ShrincsGolfCandidate.Match.CodeWP25bk
import ShrincsGolfCandidate.Match.CodeWSplitLo
/-! Masked lower-score fractional path bound: load 25, K=38 (reuses cached MB25, KB25, JB25). -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def NB25Lo : List (List (List ℕ)) := ck3W% 25 16100 (rk1 1 313 50 25 KB25 (maskLo3 313 38 MB25) (pk3b 25 16100))
theorem NB25Lor : rk1 1 313 50 25 KB25 (maskLo3 313 38 MB25) (fun R => bN (eq3 R NB25Lo)) = 1 := by decide +kernel
theorem NB25Loa : At1Lo 25 38 NB25Lo := by
  obtain ⟨V', a, b⟩ := r1Lo_ok (q := 25) (K := 38) (by decide) (by decide) MB25a
  have h1 := run1_cut KB25c NB25Lor
  rw [ot1.2.1, ot1.2.2] at b
  rw [b] at h1
  rwa [eq3_ok (bN_ok h1)] at a
theorem cLo25 : rk0 1 313 50 25 JB25 NB25Lo (cmpFracLo 25 16 1 7 8 64 42 266082472 [1, 1, 2, 4, 7, 11, 17, 25]) = 1 := by decide +kernel
theorem lo16_25 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 25 →
    MBFLo I 38 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((266082472 : ℚ) / 2 ^ 165) :=
  ld1FracLo (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) NB25Loa ot0.2 (run0_cut JB25c cLo25)
end PWE
