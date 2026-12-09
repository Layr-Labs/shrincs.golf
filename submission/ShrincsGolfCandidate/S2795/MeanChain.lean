import ShrincsGolfCandidate.S2795.Cover
import Mathlib.Tactic

/-!
# Direct coverage as a chain of 15 rounds (`MeanChain.lean`)

Relative to one target, a signature is in one of four classes in each round: same owner (0), same group (1: it opens children of the
target's owner), same low bits (2: it can join the group in the next round), other (3). The next class depends on the class and
the two leaves only (`cls_succ`), and round `r` of `coveredD` on the classes, leaves and words of round `r` only (`Cov`).
`mean_le_chain` bounds the mean of `covDir` by the value `Fg` of this chain, and `Fg_le` bounds `Fg` round by round.
-/

namespace ShrincsGolfCandidate.S2795.Mean

open Finset

/-! ### Chains -/

section
attribute [local instance 10] Classical.propDecidable

variable {T : Type}

/-- One round: covered, then the value `F` of the next state. -/
noncomputable def Stp {A : Type} [Fintype A] (C : T → A → Prop) (nx : T → A → T) (F : T → ℚ) (τ : T) : ℚ :=
  umean A fun d => if C τ d then F (nx τ d) else 0

/-- Probability that all `n` rounds are covered. -/
noncomputable def Fg : (n : ℕ) → (A : Fin n → Type) → [∀ i, Fintype (A i)] → (∀ i, T → A i → Prop) → (∀ i, T → A i → T) → T → ℚ
  | 0, _, _, _, _ => fun _ => 1
  | n + 1, A, _, C, nx => Stp (C 0) (nx 0) (Fg n (fun i => A i.succ) (fun i => C i.succ) fun i => nx i.succ)

theorem chain_le : ∀ (n : ℕ) (A : Fin n → Type) [∀ i, Fintype (A i)] (C : ∀ i, T → A i → Prop) (nx : ∀ i, T → A i → T) (τ : T)
    (ev : (∀ i, A i) → Prop) (_ : ∀ ρ, ev ρ → ∃ st : Fin (n + 1) → T, st 0 = τ ∧
      ∀ i : Fin n, C i (st i.castSucc) (ρ i) ∧ st i.succ = nx i (st i.castSucc) (ρ i)),
    umean (∀ i, A i) (fun ρ => if ev ρ then 1 else 0) ≤ Fg n A C nx τ
  | 0, A, _, C, nx, τ, ev, _ => umean_le_one_of_ind ev
  | n + 1, A, _, C, nx, τ, ev, h => by
    rw [← umean_equiv (Fin.consEquiv A), umean_prod]
    refine umean_mono fun d => ?_
    by_cases hC : C 0 τ d
    · rw [if_pos hC]
      refine chain_le n _ _ _ (nx 0 τ d) _ fun ρ hρ => ?_
      obtain ⟨st, h0, hs⟩ := h _ hρ
      refine ⟨fun i => st i.succ, ?_, fun i => ?_⟩
      · have := (hs 0).2; rw [Fin.castSucc_zero, h0] at this; exact this
      · exact hs i.succ
    · rw [if_neg hC]
      have : ∀ ρ : ∀ i : Fin n, A i.succ, (if ev (Fin.consEquiv A (d, ρ)) then (1 : ℚ) else 0) = 0 := fun ρ => if_neg fun hρ => hC (by
        obtain ⟨st, h0, hs⟩ := h _ hρ
        have := (hs 0).1; rw [Fin.castSucc_zero, h0] at this; exact this)
      rw [umean_congr this]; unfold umean; simp

/-- Good value functions: between 0 and 1, and antitone in the classes. -/
structure Good [Preorder T] (F : T → ℚ) : Prop where
  nn : ∀ τ, 0 ≤ F τ
  one : ∀ τ, F τ ≤ 1
  anti : ∀ τ τ', τ ≤ τ' → F τ' ≤ F τ

theorem Good.stp [Preorder T] {A : Type} [Fintype A] [Nonempty A] {C : T → A → Prop} {nx : T → A → T} {F : T → ℚ} (hF : Good F)
    (hC : ∀ τ τ' d, τ ≤ τ' → C τ' d → C τ d) (hn : ∀ τ τ' d, τ ≤ τ' → nx τ d ≤ nx τ' d) : Good (Stp C nx F) where
  nn τ := umean_nonneg fun d => by split_ifs; exacts [hF.nn _, le_rfl]
  one τ := (umean_mono fun d => by split_ifs; exacts [hF.one _, zero_le_one]).trans_eq (umean_const A 1)
  anti τ τ' h := umean_mono fun d => by
    by_cases h' : C τ' d
    · rw [if_pos h', if_pos (hC _ _ d h h')]; exact hF.anti _ _ (hn _ _ d h)
    · rw [if_neg h']; split_ifs; exacts [hF.nn _, le_rfl]

/-- Bound the chain round by round. -/
theorem Fg_le [Preorder T] : ∀ (n : ℕ) (A : Fin n → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (C : ∀ i, T → A i → Prop)
    (nx : ∀ i, T → A i → T) (_ : ∀ i τ τ' d, τ ≤ τ' → C i τ' d → C i τ d) (_ : ∀ i τ τ' d, τ ≤ τ' → nx i τ d ≤ nx i τ' d)
    (V : Fin (n + 1) → T → ℚ) (_ : ∀ τ, 1 ≤ V (Fin.last n) τ)
    (_ : ∀ (i : Fin n) (F : T → ℚ), Good F → (∀ τ, F τ ≤ V i.succ τ) → ∀ τ, Stp (C i) (nx i) F τ ≤ V i.castSucc τ),
    Good (Fg n A C nx) ∧ ∀ τ, Fg n A C nx τ ≤ V 0 τ
  | 0, _, _, _, _, _, _, _, _, hl, _ => ⟨⟨fun _ => zero_le_one, fun _ => le_rfl, fun _ _ _ => le_rfl⟩, hl⟩
  | n + 1, A, _, _, C, nx, hC, hn, V, hl, hs => by
    obtain ⟨g, b⟩ := Fg_le n (fun i => A i.succ) (fun i => C i.succ) (fun i => nx i.succ) (fun i => hC i.succ) (fun i => hn i.succ)
      (fun i => V i.succ) hl fun i => hs i.succ
    exact ⟨g.stp (hC 0) (hn 0), hs 0 _ g b⟩

/-! ### Classes -/

/-- Group and low-bit moduli of round `r`. -/
def mg (r : ℕ) : ℕ := if r < 2 then 32 else 64
def ml (r : ℕ) : ℕ := if r = 0 then 2 else if r = 1 then 4 else 8

def clsN (r a b : ℕ) : Fin 4 := if a = b then 0 else if a % mg r = b % mg r then 1 else if a % ml r = b % ml r then 2 else 3
/-- Class of signature `h` for target `t` in round `r`. -/
def cls (U r : ℕ) (t h : Choice) : Fin 4 := clsN r (owner U h r) (owner U t r)
/-- Next class of a signature at leaf `x`, target leaf `l`. -/
def nt (r : ℕ) (κ : Fin 4) (l x : ℕ) : Fin 4 := if x = l then ![0, 0, 1, 2] κ else if x % ml (r + 1) = l % ml (r + 1) then 2 else 3

theorem nt_mono (r : ℕ) {κ κ' : Fin 4} (h : κ ≤ κ') (l x : ℕ) : nt r κ l x ≤ nt r κ' l x := by
  unfold nt; split_ifs
  · revert h; revert κ κ'; decide
  · exact le_rfl
  · exact le_rfl

theorem owner_lt {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (c : Choice) :
    owner U c 0 < U ∧ owner U c 1 < 16 * U ∧ ∀ r, owner U c r < 512 := by
  have h0 : owner U c 0 < U := Nat.mod_lt _ (by omega)
  refine ⟨h0, ?_, ?_⟩
  · have := (c.lf ⟨0, by decide⟩).isLt
    simp only [owner, child, roundL] at *; norm_num at *; omega
  · rintro (_ | r)
    · omega
    · unfold owner child; split_ifs <;> omega

theorem leaf_lt (c : Choice) (r : ℕ) : c.leaf r < 2 ^ roundL r := by
  unfold Choice.leaf; split_ifs with h
  · exact (c.lf ⟨r, h⟩).isLt
  · positivity

theorem owner_succ (U : ℕ) (c : Choice) {r : ℕ} (hr : r < 15) : owner U c (r + 1) = (owner U c r * 2 ^ roundL r + c.leaf r) % 512 := by
  simp only [owner, Choice.leaf, dif_pos hr, child]

theorem cls_succ {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (t h : Choice) {r : ℕ} (hr : r < 14) :
    cls U (r + 1) t h = nt r (cls U r t h) (t.leaf r) (h.leaf r) := by
  obtain ⟨a0, a1, a2⟩ := owner_lt hU t
  obtain ⟨b0, b1, b2⟩ := owner_lt hU h
  have l1 := leaf_lt t r
  have l2 := leaf_lt h r
  have a3 := a2 r
  have b3 := b2 r
  unfold cls nt
  rw [owner_succ U t (by omega), owner_succ U h (by omega)]
  rcases Nat.lt_or_ge r 2 with h2 | h2
  · interval_cases r
    · simp only [roundL] at l1 l2 ⊢
      norm_num at l1 l2 ⊢
      generalize owner U t 0 = a at *; generalize owner U h 0 = b at *
      simp only [clsN, mg, ml]; norm_num
      split_ifs <;> first | rfl | omega
    · simp only [roundL] at l1 l2 ⊢
      norm_num at l1 l2 ⊢
      generalize owner U t 1 = a at *; generalize owner U h 1 = b at *
      simp only [clsN, mg, ml]; norm_num
      split_ifs <;> first | rfl | omega
  · have e : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos hr]
    rw [e] at l1 l2 ⊢
    have m1 : mg r = 64 := if_neg (by omega)
    have m2 : mg (r + 1) = 64 := if_neg (by omega)
    have m3 : ml r = 8 := by unfold ml; rw [if_neg (by omega), if_neg (by omega)]
    have m4 : ml (r + 1) = 8 := by unfold ml; rw [if_neg (by omega), if_neg (by omega)]
    norm_num at l1 l2 ⊢
    generalize owner U t r = a at *; generalize owner U h r = b at *
    simp only [clsN, m1, m2, m3, m4]
    split_ifs <;> first | rfl | omega
end
end ShrincsGolfCandidate.S2795.Mean
