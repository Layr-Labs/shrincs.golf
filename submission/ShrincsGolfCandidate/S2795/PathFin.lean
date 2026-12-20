-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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
theorem c3 {a b c : Bool} (h : bN (cond a (cond b c false) false) = 1) : a = true ∧ b = true ∧ c = true := by
  have := bN_ok h
  cases a <;> cases b <;> cases c <;> simp_all
theorem MB.mono {I : Type} [Fintype I] [DecidableEq I] {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} {m k ng g : ℕ} {P : ℕ → Prop} {a b : ℚ} (h : MB I ls L sc m k ng g P a) (hab : a ≤ b) : MB I ls L sc m k ng g P b := fun tw te l0 l π => (h tw te l0 l π).trans hab
theorem dv {f h ng q E : ℕ} (hn : 0 < ng) (hf : f ≤ h * ng ^ q) : (f : ℚ) / ((ng : ℚ) ^ q * 2 ^ E) ≤ (h : ℚ) / 2 ^ E := by
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]; exact_mod_cast hf

end P512E
