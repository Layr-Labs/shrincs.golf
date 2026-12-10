import ShrincsGolfCandidate.S2795.PathOT
import ShrincsGolfCandidate.S2795.PathCode
/-! # The tables of own signatures are right (`PathOC.lean`) -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace P512E
theorem al2_eq {α β : Type} {f : α → β → Bool} {g : α → β} (h : ∀ a b, f a b = true → g a = b) : ∀ (l : List α) (m : List β), al2 f l m = true → l.map g = m
  | [], [], _ => rfl
  | [], _ :: _, e => absurd e (by simp [al2])
  | _ :: _, [], e => absurd e (by simp [al2])
  | a :: l, b :: m, e => by
    change cond (f a b) (al2 f l m) false = true at e
    cases hf : f a b with
    | true => rw [hf] at e; rw [List.map_cons, h a b hf, al2_eq h l m e]
    | false => rw [hf] at e; exact absurd e (by simp)
theorem eq3_ok {V C : List (List (List ℕ))} (h : eq3 V C = true) : V = C := by
  have h1 : ∀ a b : ℕ, Nat.beq a b = true → id a = b := fun a b h => Nat.eq_of_beq_eq_true h
  have h2 := fun (a b : List ℕ) (h : al2 Nat.beq a b = true) => (List.map_id a).symm.trans (al2_eq h1 a b h)
  have h3 := fun (a b : List (List ℕ)) (h : al2 (al2 Nat.beq) a b = true) => (List.map_id a).symm.trans (al2_eq (g := id) h2 a b h)
  exact (List.map_id V).symm.trans (al2_eq (g := id) h3 V C h)
theorem bN_ok {b : Bool} (h : bN b = 1) : b = true := by cases b with | true => rfl | false => exact absurd h (by simp [bN])

theorem cP01 : ow0 1 288 0 (fun L => bN (eq3 L OP01)) = 1 := by decide +kernel
theorem cN01 : ow0 1 288 1 (fun L => bN (eq3 L ON01)) = 1 := by decide +kernel
theorem cP02 : ow0 2 313 0 (fun L => bN (eq3 L OP02)) = 1 := by decide +kernel
theorem cN02 : ow0 2 313 1 (fun L => bN (eq3 L ON02)) = 1 := by decide +kernel
theorem cP11 : ow1 1 288 0 (fun L => bN (eq3 L OP11)) = 1 := by decide +kernel
theorem cN11 : ow1 1 288 1 (fun L => bN (eq3 L ON11)) = 1 := by decide +kernel
theorem cP12 : ow1 2 313 0 (fun L => bN (eq3 L OP12)) = 1 := by decide +kernel
theorem cN12 : ow1 2 313 1 (fun L => bN (eq3 L ON12)) = 1 := by decide +kernel

/-- Own signatures of rounds 1 and 0 by sign. -/
noncomputable abbrev O1 (m W neg : ℕ) : List (List (List ℕ)) := OWT 167 m W neg 6 7 7 4 ((2 ^ W) ^ 16 + 7) 4 2 1
noncomputable abbrev O0 (m W neg : ℕ) : List (List (List ℕ)) := OWT 173 m W neg 4 6 8 8 (2 * (2 ^ W) ^ 16 + 6) ((2 ^ W) ^ 16 + 3) 2 1
theorem o1 {m W neg : ℕ} {C : List (List (List ℕ))} (h : ow1 m W neg (fun L => bN (eq3 L C)) = 1) : O1 m W neg = C := by rw [ow1_eq] at h; exact eq3_ok (bN_ok h)
theorem o0 {m W neg : ℕ} {C : List (List (List ℕ))} (h : ow0 m W neg (fun L => bN (eq3 L C)) = 1) : O0 m W neg = C := by rw [ow0_eq] at h; exact eq3_ok (bN_ok h)
theorem ot1 : (O1 1 288 0 = OP11 ∧ O1 1 288 1 = ON11) ∧ O1 2 313 0 = OP12 ∧ O1 2 313 1 = ON12 := ⟨⟨o1 cP11, o1 cN11⟩, o1 cP12, o1 cN12⟩
theorem ot0 : (O0 1 288 0 = OP01 ∧ O0 1 288 1 = ON01) ∧ O0 2 313 0 = OP02 ∧ O0 2 313 1 = ON02 := ⟨⟨o0 cP01, o0 cN01⟩, o0 cP02, o0 cN02⟩

theorem cP01W : ow0W 1 288 0 (fun L => bN (eq3 L OP01W)) = 1 := by decide +kernel
theorem cN01W : ow0W 1 288 1 (fun L => bN (eq3 L ON01W)) = 1 := by decide +kernel
theorem cP02W : ow0W 2 313 0 (fun L => bN (eq3 L OP02W)) = 1 := by decide +kernel
theorem cN02W : ow0W 2 313 1 (fun L => bN (eq3 L ON02W)) = 1 := by decide +kernel
theorem cP11W : ow1W 1 288 0 (fun L => bN (eq3 L OP11W)) = 1 := by decide +kernel
theorem cN11W : ow1W 1 288 1 (fun L => bN (eq3 L ON11W)) = 1 := by decide +kernel
theorem cP12W : ow1W 2 313 0 (fun L => bN (eq3 L OP12W)) = 1 := by decide +kernel
theorem cN12W : ow1W 2 313 1 (fun L => bN (eq3 L ON12W)) = 1 := by decide +kernel

/-- Weighted own signatures of rounds 1 and 0 (`N = 512`) by sign. -/
noncomputable abbrev O1W (m W neg : ℕ) : List (List (List ℕ)) := OWTW wbl1W 512 m W neg 6 7 7 4 ((2 ^ W) ^ 16 + 7) 4 2 1
noncomputable abbrev O0W (m W neg : ℕ) : List (List (List ℕ)) := OWTW wbl0W 512 m W neg 4 6 8 8 (2 * (2 ^ W) ^ 16 + 6) ((2 ^ W) ^ 16 + 3) 2 1
theorem o1W {m W neg : ℕ} {C : List (List (List ℕ))} (h : ow1W m W neg (fun L => bN (eq3 L C)) = 1) : O1W m W neg = C := by rw [ow1W_eq] at h; exact eq3_ok (bN_ok h)
theorem o0W {m W neg : ℕ} {C : List (List (List ℕ))} (h : ow0W m W neg (fun L => bN (eq3 L C)) = 1) : O0W m W neg = C := by rw [ow0W_eq] at h; exact eq3_ok (bN_ok h)
theorem ot1W : (O1W 1 288 0 = OP11W ∧ O1W 1 288 1 = ON11W) ∧ O1W 2 313 0 = OP12W ∧ O1W 2 313 1 = ON12W := ⟨⟨o1W cP11W, o1W cN11W⟩, o1W cP12W, o1W cN12W⟩
theorem ot0W : (O0W 1 288 0 = OP01W ∧ O0W 1 288 1 = ON01W) ∧ O0W 2 313 0 = OP02W ∧ O0W 2 313 1 = ON02W := ⟨⟨o0W cP01W, o0W cN01W⟩, o0W cP02W, o0W cN02W⟩
end P512E
