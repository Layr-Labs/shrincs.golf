import ShrincsGolfCandidate.Match.CodeWP24b1
import ShrincsGolfCandidate.Match.CodeWP24bj
import ShrincsGolfCandidate.Match.CodeWP24bk
import ShrincsGolfCandidate.Match.CodeWSplitLo
/-! Masked lower-score fractional path bound: load 24, K=38 (reuses cached MB24, KB24, JB24). -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def NB24Lo : List (List (List ℕ)) := ck3W% 24 16100 (rk1 1 313 50 24 KB24 (maskLo3 313 38 MB24) (pk3b 24 16100))
theorem NB24Lor : rk1 1 313 50 24 KB24 (maskLo3 313 38 MB24) (fun R => bN (eq3 R NB24Lo)) = 1 := by decide +kernel
theorem NB24Loa : At1Lo 24 38 NB24Lo := by
  obtain ⟨V', a, b⟩ := r1Lo_ok (q := 24) (K := 38) (by decide) (by decide) MB24a
  have h1 := run1_cut KB24c NB24Lor
  rw [ot1.2.1, ot1.2.2] at b
  rw [b] at h1
  rwa [eq3_ok (bN_ok h1)] at a
theorem cLo24 : rk0 1 313 50 24 JB24 NB24Lo (cmpFracLo 24 16 1 7 8 64 42 163011199 [1, 1, 2, 4, 7, 11, 17, 25]) = 1 := by decide +kernel
theorem lo16_24 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 24 →
    MBFLo I 38 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((163011199 : ℚ) / 2 ^ 165) :=
  ld1FracLo (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) NB24Loa ot0.2 (run0_cut JB24c cLo24)
end PWE
