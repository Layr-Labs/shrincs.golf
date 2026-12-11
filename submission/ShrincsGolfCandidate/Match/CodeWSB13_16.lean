import ShrincsGolfCandidate.Match.CodeWPathCut
import ShrincsGolfCandidate.Match.CodeWSplitLo
/-! Merged masked lower-score fractional path bounds: loads 13..16. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

-- === CodeWSB13 ===
namespace PWE
open P512E
noncomputable def MB13 : List (List (List ℕ)) := ck3W% 13 16100 (midW mB 13 12 (P512.init 13 mB.T) (pk3b 13 16100))
theorem MB13c : midW mB 13 12 (P512.init 13 mB.T) (fun R => bN (eq3 R MB13)) = 1 := by decide +kernel
theorem MB13a : At2w mB 13 MB13 := midW_lit (j := 0) (n := 12) okB (by decide) (Eq.refl 12) (at2_0 okB) MB13c
theorem cLo13 : run1 1 313 171 50 13 OP12 ON12 (maskLo3 313 35 MB13) (fun V => run0 1 313 171 50 13 OP02 ON02 V (cmpFracLo 13 16 1 7 8 64 42 41508 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_13 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 13 →
    MBFLo I 35 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((41508 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB13a ot1.2 ot0.2 cLo13
end PWE

-- === CodeWSB14 ===
namespace PWE
open P512E
noncomputable def MB14 : List (List (List ℕ)) := ck3W% 14 16100 (midW mB 14 12 (P512.init 14 mB.T) (pk3b 14 16100))
theorem MB14c : midW mB 14 12 (P512.init 14 mB.T) (fun R => bN (eq3 R MB14)) = 1 := by decide +kernel
theorem MB14a : At2w mB 14 MB14 := midW_lit (j := 0) (n := 12) okB (by decide) (Eq.refl 12) (at2_0 okB) MB14c
theorem cLo14 : run1 1 313 171 50 14 OP12 ON12 (maskLo3 313 35 MB14) (fun V => run0 1 313 171 50 14 OP02 ON02 V (cmpFracLo 14 16 1 7 8 64 42 89610 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_14 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 14 →
    MBFLo I 35 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((89610 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB14a ot1.2 ot0.2 cLo14
end PWE

-- === CodeWSB15 ===
namespace PWE
open P512E
noncomputable def MB15 : List (List (List ℕ)) := ck3W% 15 16100 (midW mB 15 12 (P512.init 15 mB.T) (pk3b 15 16100))
theorem MB15c : midW mB 15 12 (P512.init 15 mB.T) (fun R => bN (eq3 R MB15)) = 1 := by decide +kernel
theorem MB15a : At2w mB 15 MB15 := midW_lit (j := 0) (n := 12) okB (by decide) (Eq.refl 12) (at2_0 okB) MB15c
theorem cLo15 : run1 1 313 171 50 15 OP12 ON12 (maskLo3 313 36 MB15) (fun V => run0 1 313 171 50 15 OP02 ON02 V (cmpFracLo 15 16 1 7 8 64 42 332938 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_15 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 15 →
    MBFLo I 36 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((332938 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB15a ot1.2 ot0.2 cLo15
end PWE

-- === CodeWSB16 ===
namespace PWE
open P512E
noncomputable def MB16 : List (List (List ℕ)) := ck3W% 16 16100 (midW mB 16 12 (P512.init 16 mB.T) (pk3b 16 16100))
theorem MB16c : midW mB 16 12 (P512.init 16 mB.T) (fun R => bN (eq3 R MB16)) = 1 := by decide +kernel
theorem MB16a : At2w mB 16 MB16 := midW_lit (j := 0) (n := 12) okB (by decide) (Eq.refl 12) (at2_0 okB) MB16c
theorem cLo16 : run1 1 313 171 50 16 OP12 ON12 (maskLo3 313 36 MB16) (fun V => run0 1 313 171 50 16 OP02 ON02 V (cmpFracLo 16 16 1 7 8 64 42 662022 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_16 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 16 →
    MBFLo I 36 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((662022 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB16a ot1.2 ot0.2 cLo16
end PWE
