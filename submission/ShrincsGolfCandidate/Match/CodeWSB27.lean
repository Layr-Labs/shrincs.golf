import ShrincsGolfCandidate.Match.CodeWP27b2
import ShrincsGolfCandidate.Match.CodeWP27bj
import ShrincsGolfCandidate.Match.CodeWP27bk
import ShrincsGolfCandidate.Match.CodeWSplitLo
/-! Masked lower-score fractional path bound: load 27, K=39 (reuses cached MB27, KB27, JB27). -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def NB27Lo : List (List (List ℕ)) := ck3W% 27 16100 (rk1 1 313 50 27 KB27 (maskLo3 313 39 MB27) (pk3b 27 16100))
theorem NB27Lor : rk1 1 313 50 27 KB27 (maskLo3 313 39 MB27) (fun R => bN (eq3 R NB27Lo)) = 1 := by decide +kernel
theorem NB27Loa : At1Lo 27 39 NB27Lo := by
  obtain ⟨V', a, b⟩ := r1Lo_ok (q := 27) (K := 39) (by decide) (by decide) MB27a
  have h1 := run1_cut KB27c NB27Lor
  rw [ot1.2.1, ot1.2.2] at b
  rw [b] at h1
  rwa [eq3_ok (bN_ok h1)] at a
theorem cLo27 : rk0 1 313 50 27 JB27 NB27Lo (cmpFracLo 27 16 1 7 8 64 42 1006456934 [1, 1, 2, 4, 7, 11, 17, 25]) = 1 := by decide +kernel
theorem lo16_27 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 27 →
    MBFLo I 39 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((1006456934 : ℚ) / 2 ^ 165) :=
  ld1FracLo (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) NB27Loa ot0.2 (run0_cut JB27c cLo27)
end PWE
