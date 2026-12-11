import ShrincsGolfCandidate.Match.CodeWP24b1
import ShrincsGolfCandidate.Match.CodeWP24bj
import ShrincsGolfCandidate.Match.CodeWP24bk
import ShrincsGolfCandidate.Match.CodeWSplitLo
import ShrincsGolfCandidate.Match.CodeWP25b1
import ShrincsGolfCandidate.Match.CodeWP25bj
import ShrincsGolfCandidate.Match.CodeWP25bk
import ShrincsGolfCandidate.Match.CodeWP26b2
import ShrincsGolfCandidate.Match.CodeWP26bj
import ShrincsGolfCandidate.Match.CodeWP26bk
import ShrincsGolfCandidate.Match.CodeWP27b2
import ShrincsGolfCandidate.Match.CodeWP27bj
import ShrincsGolfCandidate.Match.CodeWP27bk
import ShrincsGolfCandidate.Match.CodeWP28b3
import ShrincsGolfCandidate.Match.CodeWP28bj
import ShrincsGolfCandidate.Match.CodeWP28bk
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

-- === CodeWSB24 ===
/-! Masked lower-score fractional path bound: load 24, K=38 (reuses cached MB24, KB24, JB24). -/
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

-- === CodeWSB25 ===
/-! Masked lower-score fractional path bound: load 25, K=38 (reuses cached MB25, KB25, JB25). -/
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

-- === CodeWSB26 ===
/-! Masked lower-score fractional path bound: load 26, K=38 (reuses cached MB26, KB26, JB26). -/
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

-- === CodeWSB27 ===
/-! Masked lower-score fractional path bound: load 27, K=39 (reuses cached MB27, KB27, JB27). -/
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

-- === CodeWSB28 ===
/-! Masked lower-score fractional path bound: load 28, K=39 (reuses cached MB28, KB28, JB28). -/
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
