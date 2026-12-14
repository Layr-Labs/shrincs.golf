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
theorem cLo17 : run1 1 313 171 50 17 OP12 ON12 (maskLo3 313 36 MB17) (fun V => run0 1 313 171 50 17 OP02 ON02 V (cmpFracLo 17 16 1 7 8 64 42 1310383 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_17 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 17 →
    MBFLo I 36 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((1310383 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB17a ot1.2 ot0.2 cLo17
end PWE

-- === CodeWSB18 ===
namespace PWE
open P512E
theorem cLo18 : run1 1 313 171 50 18 OP12 ON12 (maskLo3 313 36 MB18) (fun V => run0 1 313 171 50 18 OP02 ON02 V (cmpFracLo 18 16 1 7 8 64 42 2470548 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_18 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 18 →
    MBFLo I 36 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((2470548 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB18a ot1.2 ot0.2 cLo18
end PWE

-- === CodeWSB19 ===
namespace PWE
open P512E
theorem cLo19 : run1 1 313 171 50 19 OP12 ON12 (maskLo3 313 37 MB19) (fun V => run0 1 313 171 50 19 OP02 ON02 V (cmpFracLo 19 16 1 7 8 64 42 7379152 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by decide +kernel
theorem lo16_19 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 19 →
    MBFLo I 37 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((7379152 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB19a ot1.2 ot0.2 cLo19
end PWE

-- === CodeWSB20 ===
namespace PWE
open P512E
private noncomputable def masked20 : List (List (List ℕ)) :=
  ck3W% 20 16100 (run1 1 313 171 50 20 OP12 ON12 (maskLo3 313 37 MB20) (pk3b 20 16100))

private theorem masked20_eq : run1 1 313 171 50 20 OP12 ON12 (maskLo3 313 37 MB20)
    (fun R => bN (eq3 R masked20)) = 1 := by decide +kernel

theorem cLo20 : run1 1 313 171 50 20 OP12 ON12 (maskLo3 313 37 MB20) (fun V => run0 1 313 171 50 20 OP02 ON02 V (cmpFracLo 20 16 1 7 8 64 42 13197139 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by
  obtain ⟨V, _, h⟩ := r1Lo_ok (q := 20) (K := 37) (by decide) (by decide) MB20a
  rw [ot1.2.1, ot1.2.2] at h
  have eq := masked20_eq
  rw [h] at eq
  rw [h, eq3_ok (bN_ok eq)]
  decide +kernel
theorem lo16_20 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 20 →
    MBFLo I 37 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((13197139 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB20a ot1.2 ot0.2 cLo20
end PWE

-- === CodeWSB21 ===
namespace PWE
open P512E
private noncomputable def masked21 : List (List (List ℕ)) :=
  ck3W% 21 16100 (run1 1 313 171 50 21 OP12 ON12 (maskLo3 313 37 MB21) (pk3b 21 16100))

private theorem masked21_eq : run1 1 313 171 50 21 OP12 ON12 (maskLo3 313 37 MB21)
    (fun R => bN (eq3 R masked21)) = 1 := by decide +kernel

theorem cLo21 : run1 1 313 171 50 21 OP12 ON12 (maskLo3 313 37 MB21) (fun V => run0 1 313 171 50 21 OP02 ON02 V (cmpFracLo 21 16 1 7 8 64 42 23144553 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by
  obtain ⟨V, _, h⟩ := r1Lo_ok (q := 21) (K := 37) (by decide) (by decide) MB21a
  rw [ot1.2.1, ot1.2.2] at h
  have eq := masked21_eq
  rw [h] at eq
  rw [h, eq3_ok (bN_ok eq)]
  decide +kernel
theorem lo16_21 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 21 →
    MBFLo I 37 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((23144553 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB21a ot1.2 ot0.2 cLo21
end PWE

-- === CodeWSB22 ===
namespace PWE
open P512E
private noncomputable def masked22 : List (List (List ℕ)) :=
  ck3W% 22 16100 (run1 1 313 171 50 22 OP12 ON12 (maskLo3 313 38 MB22) (pk3b 22 16100))

private theorem masked22_eq : run1 1 313 171 50 22 OP12 ON12 (maskLo3 313 38 MB22)
    (fun R => bN (eq3 R masked22)) = 1 := by decide +kernel

theorem cLo22 : run1 1 313 171 50 22 OP12 ON12 (maskLo3 313 38 MB22) (fun V => run0 1 313 171 50 22 OP02 ON02 V (cmpFracLo 22 16 1 7 8 64 42 61118566 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by
  obtain ⟨V, _, h⟩ := r1Lo_ok (q := 22) (K := 38) (by decide) (by decide) MB22a
  rw [ot1.2.1, ot1.2.2] at h
  have eq := masked22_eq
  rw [h] at eq
  rw [h, eq3_ok (bN_ok eq)]
  decide +kernel
theorem lo16_22 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 22 →
    MBFLo I 38 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((61118566 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB22a ot1.2 ot0.2 cLo22
end PWE

-- === CodeWSB23 ===
namespace PWE
open P512E
private noncomputable def masked23 : List (List (List ℕ)) :=
  ck3W% 23 16100 (run1 1 313 171 50 23 OP12 ON12 (maskLo3 313 38 MB23) (pk3b 23 16100))

private theorem masked23_eq : run1 1 313 171 50 23 OP12 ON12 (maskLo3 313 38 MB23)
    (fun R => bN (eq3 R masked23)) = 1 := by decide +kernel

theorem cLo23 : run1 1 313 171 50 23 OP12 ON12 (maskLo3 313 38 MB23) (fun V => run0 1 313 171 50 23 OP02 ON02 V (cmpFracLo 23 16 1 7 8 64 42 102876346 [1, 1, 2, 4, 7, 11, 17, 25])) = 1 := by
  obtain ⟨V, _, h⟩ := r1Lo_ok (q := 23) (K := 38) (by decide) (by decide) MB23a
  rw [ot1.2.1, ot1.2.2] at h
  have eq := masked23_eq
  rw [h] at eq
  rw [h, eq3_ok (bN_ok eq)]
  decide +kernel
theorem lo16_23 : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = 23 →
    MBFLo I 38 16 1 64 42 [1, 1, 2, 4, 7, 11, 17, 25] ((102876346 : ℚ) / 2 ^ 165) :=
  ld2FracLo (by decide) (by decide) (by decide) (by decide) (by constructor <;> decide) (Or.inl rfl) MB23a ot1.2 ot0.2 cLo23
end PWE
