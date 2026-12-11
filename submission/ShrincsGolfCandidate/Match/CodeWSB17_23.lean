import ShrincsGolfCandidate.Match.CodeWP17b
import ShrincsGolfCandidate.Match.CodeWSplitLo
import ShrincsGolfCandidate.Match.CodeWP19b
import ShrincsGolfCandidate.Match.CodeWP21b
import ShrincsGolfCandidate.Match.CodeWP22b
import ShrincsGolfCandidate.Match.CodeWP23b
/-! Merged masked lower-score fractional path bounds: loads 17..23. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

-- === CodeWSB17 ===
namespace PWE
open P512E
theorem cLo17 : run1 1 313 171 50 17 OP12 ON12 (maskLo3 313 36 MB17) (fun V => run0 1 313 171 50 17 OP02 ON02 V (cmpFracLo 17 16 1 7 8 64 42 1278697 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_17 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 17 →
    MBFLo I 36 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((1278697 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB17a ot1.2 ot0.2 cLo17
end PWE

-- === CodeWSB18 ===
namespace PWE
open P512E
theorem cLo18 : run1 1 313 171 50 18 OP12 ON12 (maskLo3 313 36 MB18) (fun V => run0 1 313 171 50 18 OP02 ON02 V (cmpFracLo 18 16 1 7 8 64 42 2405617 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_18 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 18 →
    MBFLo I 36 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((2405617 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB18a ot1.2 ot0.2 cLo18
end PWE

-- === CodeWSB19 ===
namespace PWE
open P512E
theorem cLo19 : run1 1 313 171 50 19 OP12 ON12 (maskLo3 313 37 MB19) (fun V => run0 1 313 171 50 19 OP02 ON02 V (cmpFracLo 19 16 1 7 8 64 42 7156045 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_19 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 19 →
    MBFLo I 37 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((7156045 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB19a ot1.2 ot0.2 cLo19
end PWE

-- === CodeWSB20 ===
namespace PWE
open P512E
theorem cLo20 : run1 1 313 171 50 20 OP12 ON12 (maskLo3 313 37 MB20) (fun V => run0 1 313 171 50 20 OP02 ON02 V (cmpFracLo 20 16 1 7 8 64 42 12774695 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_20 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 20 →
    MBFLo I 37 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((12774695 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB20a ot1.2 ot0.2 cLo20
end PWE

-- === CodeWSB21 ===
namespace PWE
open P512E
theorem cLo21 : run1 1 313 171 50 21 OP12 ON12 (maskLo3 313 37 MB21) (fun V => run0 1 313 171 50 21 OP02 ON02 V (cmpFracLo 21 16 1 7 8 64 42 22366400 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_21 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 21 →
    MBFLo I 37 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((22366400 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB21a ot1.2 ot0.2 cLo21
end PWE

-- === CodeWSB22 ===
namespace PWE
open P512E
theorem cLo22 : run1 1 313 171 50 22 OP12 ON12 (maskLo3 313 38 MB22) (fun V => run0 1 313 171 50 22 OP02 ON02 V (cmpFracLo 22 16 1 7 8 64 42 58587069 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_22 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 22 →
    MBFLo I 38 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((58587069 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB22a ot1.2 ot0.2 cLo22
end PWE

-- === CodeWSB23 ===
namespace PWE
open P512E
theorem cLo23 : run1 1 313 171 50 23 OP12 ON12 (maskLo3 313 38 MB23) (fun V => run0 1 313 171 50 23 OP02 ON02 V (cmpFracLo 23 16 1 7 8 64 42 98463957 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_23 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 23 →
    MBFLo I 38 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((98463957 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB23a ot1.2 ot0.2 cLo23
end PWE
