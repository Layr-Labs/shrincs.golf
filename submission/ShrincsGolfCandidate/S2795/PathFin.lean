-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PathMid
/-! # One load: the kernel check (`PathFin.lean`) -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace P512E
open Finset
open P512S (scQ)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 nth mp)

/-- The start sums of 16, 32 and 64 first owners against `h`, `h'`, `h''` (scale `2 ^ E`); a path is heavy if its score is below `t`, `t'`, `t''`. -/
noncomputable def cmp (μ : Mo2) (q t t' t'' h h' h'' : ℕ) (R : List (List (List ℕ))) : ℕ :=
  force (Nat.pow 16 q) fun d => force (Nat.pow 32 q) fun e => cond (Nat.ble μ.p 0)
    (bN (cond (Nat.ble (fin μ.W q 0 7 8 (Nat.sub 50 t) t R) (Nat.mul h d)) (cond (Nat.ble (fin μ.W q 0 15 16 (Nat.sub 50 t') t' R) (Nat.mul h' e)) (Nat.ble (fin μ.W q 1 15 16 (Nat.sub 50 t'') t'' R) (Nat.mul h'' e)) false) false))
    (bN (cond (Nat.ble (fin μ.W q 0 7 8 0 (Nat.sub 51 t) R) (Nat.mul h d)) (cond (Nat.ble (fin μ.W q 0 15 16 0 (Nat.sub 51 t') R) (Nat.mul h' e)) (Nat.ble (fin μ.W q 1 15 16 0 (Nat.sub 51 t'') R) (Nat.mul h'' e)) false) false))
/-- `pk3` for at most 32 entries per list, by halving: smaller intermediate numbers. Only used to write numerals. -/
noncomputable def pf (n w : ℕ) (l : List ℕ) : List ℕ := tb n fun i => Nat.add (nth 0 l (Nat.mul 2 i)) (Nat.shiftLeft (nth 0 l (Nat.succ (Nat.mul 2 i))) w)
noncomputable def pb (w : ℕ) (l : List ℕ) : ℕ := force1 (pf 16 w l) fun l => force1 (pf 8 (Nat.mul w 2) l) fun l => force1 (pf 4 (Nat.mul w 4) l) fun l => force1 (pf 2 (Nat.mul w 8) l) fun l => nth 0 (pf 1 (Nat.mul w 16) l) 0
noncomputable def pk3b (q w : ℕ) (l : List (List (List ℕ))) : ℕ := pb (Nat.mul (Nat.mul w (Nat.succ q)) (Nat.succ q)) (mp (fun r => pb (Nat.mul w (Nat.succ q)) (mp (pb w) r)) l)

/-- Scores counted by moment `p + 1`: heavy for `p = 0`, light for `p = 1`. -/
def Pm (p t z : ℕ) : Prop := if p = 0 then z < t else t ≤ z
/-- **One load, one moment**: the three model bounds. -/
def Ld (μ : Mo2) (q t t' t'' h h' h'' : ℕ) : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → MB I ls μ.L scQ (μ.p + 1) 12 16 1 (Pm μ.p t) ((h : ℚ) / 2 ^ μ.E) ∧
  MB I ls μ.L scQ (μ.p + 1) 12 32 1 (Pm μ.p t') ((h' : ℚ) / 2 ^ μ.E) ∧ MB I ls μ.L scQ (μ.p + 1) 12 32 2 (Pm μ.p t'') ((h'' : ℚ) / 2 ^ μ.E)
theorem c3 {a b c : Bool} (h : bN (cond a (cond b c false) false) = 1) : a = true ∧ b = true ∧ c = true := by
  have := bN_ok h
  cases a <;> cases b <;> cases c <;> simp_all
theorem MB.mono {I : Type} [Fintype I] [DecidableEq I] {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} {m k ng g : ℕ} {P : ℕ → Prop} {a b : ℚ} (h : MB I ls L sc m k ng g P a) (hab : a ≤ b) : MB I ls L sc m k ng g P b := fun tw te l0 l π => (h tw te l0 l π).trans hab
theorem dv {f h ng q E : ℕ} (hn : 0 < ng) (hf : f ≤ h * ng ^ q) : (f : ℚ) / ((ng : ℚ) ^ q * 2 ^ E) ≤ (h : ℚ) / 2 ^ E := by
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]; exact_mod_cast hf

/-- From the table after round 1. -/
theorem ld1 {μ : Mo2} (H : MOK μ) {q t t' t'' h h' h'' : ℕ} (hq : q ≤ 28) (ht : t ≤ 50 ∧ t' ≤ 50 ∧ t'' ≤ 50) {V P N : List (List (List ℕ))} (hV : At1 μ q V) (hO : O0 (μ.p + 1) μ.W 0 = P ∧ O0 (μ.p + 1) μ.W 1 = N)
    (c : run0 μ.p μ.W μ.Pw 50 q P N V (cmp μ q t t' t'' h h' h'') = 1) : Ld μ q t t' t'' h h' h'' := by
  obtain ⟨R, a, b⟩ := r0_ok H hq hV hO
  rw [b] at c
  unfold cmp at c
  rw [force_eq, force_eq] at c
  intro I _ _ hI
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp H.hp with h0 | h0
  · rw [show Nat.ble μ.p 0 = true by rw [h0]; rfl, cond_true] at c
    obtain ⟨c1, c2, c3⟩ := c3 c
    have hp : ∀ t ≤ 50, ∀ z, Pm μ.p t z → 50 + μ.p - (50 - t) - t ≤ min z 50 ∧ min z 50 < 50 + μ.p - (50 - t) := fun t ht z hz => by unfold Pm at hz; rw [if_pos h0] at hz; omega
    exact ⟨(a ng16 (Or.inl rfl) (by omega) (hp t ht.1) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c1)), (a ng32 (Or.inl rfl) (by omega) (hp t' ht.2.1) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c2)),
      (a ng32 (Or.inr rfl) (by omega) (hp t'' ht.2.2) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c3))⟩
  · rw [show Nat.ble μ.p 0 = false by rw [h0]; rfl, cond_false] at c
    obtain ⟨c1, c2, c3⟩ := c3 c
    have hp : ∀ t ≤ 50, ∀ z, Pm μ.p t z → 50 + μ.p - 0 - (51 - t) ≤ min z 50 ∧ min z 50 < 50 + μ.p - 0 := fun t ht z hz => by unfold Pm at hz; rw [if_neg (by omega)] at hz; omega
    exact ⟨(a ng16 (Or.inl rfl) (by omega) (hp t ht.1) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c1)), (a ng32 (Or.inl rfl) (by omega) (hp t' ht.2.1) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c2)),
      (a ng32 (Or.inr rfl) (by omega) (hp t'' ht.2.2) hI).mono (dv (by norm_num) (Nat.le_of_ble_eq_true c3))⟩
/-- From the table after the middle rounds. -/
theorem ld2 {μ : Mo2} (H : MOK μ) {q t t' t'' h h' h'' : ℕ} (hq : q ≤ 28) (ht : t ≤ 50 ∧ t' ≤ 50 ∧ t'' ≤ 50) {V P N P' N' : List (List (List ℕ))} (hV : At2w μ q V) (hO' : O1 (μ.p + 1) μ.W 0 = P' ∧ O1 (μ.p + 1) μ.W 1 = N') (hO : O0 (μ.p + 1) μ.W 0 = P ∧ O0 (μ.p + 1) μ.W 1 = N)
    (c : run1 μ.p μ.W μ.Pw 50 q P' N' V (fun V => run0 μ.p μ.W μ.Pw 50 q P N V (cmp μ q t t' t'' h h' h'')) = 1) : Ld μ q t t' t'' h h' h'' := by
  obtain ⟨V', a, b⟩ := r1_ok H hq hV
  rw [hO'.1, hO'.2] at b
  rw [b] at c
  exact ld1 H hq ht a hO c
/-- In one piece. -/
theorem ld0 {μ : Mo2} (H : MOK μ) {q t t' t'' h h' h'' : ℕ} (hq : q ≤ 28) (ht : t ≤ 50 ∧ t' ≤ 50 ∧ t'' ≤ 50) {P N P' N' : List (List (List ℕ))} (hO' : O1 (μ.p + 1) μ.W 0 = P' ∧ O1 (μ.p + 1) μ.W 1 = N') (hO : O0 (μ.p + 1) μ.W 0 = P ∧ O0 (μ.p + 1) μ.W 1 = N)
    (c : midW μ q 12 (P512.init q μ.T) (fun V => run1 μ.p μ.W μ.Pw 50 q P' N' V fun V => run0 μ.p μ.W μ.Pw 50 q P N V (cmp μ q t t' t'' h h' h'')) = 1) : Ld μ q t t' t'' h h' h'' := by
  obtain ⟨V, a, b⟩ := midW_ok H hq (j := 0) (n := 12) rfl (at2_0 H)
  rw [b] at c
  exact ld2 H hq ht a hO' hO c
end P512E
