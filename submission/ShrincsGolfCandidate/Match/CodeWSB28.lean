import ShrincsGolfCandidate.Match.CodeWP28b3
import ShrincsGolfCandidate.Match.CodeWP28bj
import ShrincsGolfCandidate.Match.CodeWP28bk
import ShrincsGolfCandidate.Match.CodeWSplitLo
/-! Masked lower-score fractional path bound: load 28, K=39 (reuses cached MB28, KB28, JB28). -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def NB28Lo : List (List (List ℕ)) := ck3W% 28 16100 (rk1 1 313 50 28 KB28 (maskLo3 313 39 MB28) (pk3b 28 16100))
theorem NB28Lor : rk1 1 313 50 28 KB28 (maskLo3 313 39 MB28) (fun R => bN (eq3 R NB28Lo)) = 1 := by decide +kernel
theorem NB28Loa : At1Lo 28 39 NB28Lo := by
  obtain ⟨V', a, b⟩ := r1Lo_ok (q := 28) (K := 39) (by decide) (by decide) MB28a
  have h1 := run1_cut KB28c NB28Lor
  rw [ot1.2.1, ot1.2.2] at b
  rw [b] at h1
  rwa [eq3_ok (bN_ok h1)] at a
theorem cLo28 : rk0 1 313 50 28 JB28 NB28Lo (cmpFracLo 28 16 1 7 8 64 42 1574871872 [1, 1, 2, 4, 7, 11, 17, 25]) = 1 := by decide +kernel
theorem lo16_28 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 28 →
    MBFLo I 39 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((1574871872 : ℚ) / 2 ^ 165) :=
  ld1FracLo (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) NB28Loa ot0.2 (run0_cut JB28c cLo28)
end PWE
