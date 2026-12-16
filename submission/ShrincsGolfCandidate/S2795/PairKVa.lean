-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairEF
import ShrincsGolfCandidate.S2795.PairKTb
import ShrincsGolfCandidate.S2795.PairKSb

set_option Elab.async false
namespace P512G
set_option maxRecDepth 1000000
clit PR := PRg
theorem PR_eq : PRg = PR := e3_eq _ _ (by decide +kernel)
def DL1 := DLg 8 PR R11

set_option exponentiation.threshold 1000000
def WuS4 := wX 4 1229 1024
def uS4 := gnS 8 29 28 255 B560 P64 Q40 WuS4 4 1 DL1
def WuS2 := wX 2 1229 1024
def uS2 := gnS 8 29 28 255 B560 P64 Q40 WuS2 2 2 DL1
def WuS1 := wX 1 1229 1024
def uS1 := gnS 8 29 28 255 B560 P64 Q40 WuS1 1 3 DL1
end P512G

namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
def WuS12 := wX 12 1229 1024
def uS12 := gnS 8 29 28 255 B560 P64 Q40 WuS12 12 0 DL1
def WuS10 := wX 10 1229 1024
def uS10 := gnS 8 29 28 255 B560 P64 Q40 WuS10 10 0 DL1
def WuS9 := wX 9 1229 1024
def uS9 := gnS 8 29 28 255 B560 P64 Q40 WuS9 9 0 DL1
def WuS8 := wY 1024 1058
def uS8 := gnS 8 29 28 255 B560 P64 Q40 WuS8 8 0 DL1
end P512G

namespace P512G
set_option linter.unusedVariables false
set_option maxRecDepth 100000
open P512S
/-- Pick by class. -/
def pk (l : List (ℕ × List (List ℕ))) (e : Lf) : List (List ℕ) := (l.lookup e.val).getD []
def uS : Lf → List (List ℕ) := pk [(4, uS4), (2, uS2), (1, uS1), (12, uS12), (10, uS10), (9, uS9)]
/-! ### Round 1 -/
theorem rA_cs : ∀ e : Lf, e ≠ 0 → e ≠ 8 → rA e = 4 ∨ rA e = 2 ∨ rA e = 1 ∨ rA e = 12 ∨ rA e = 10 ∨ rA e = 9 := by decide +kernel
/-! ### Round 0 -/
theorem rZ_0 : rZ 0 = 0 := by decide +kernel
theorem rZ_H : ∀ e : Lf, e.val % 4 = 0 → e ≠ 0 → rZ e = 4 ∨ rZ e = 8 := by decide +kernel
theorem rZ_D : ∀ e : Lf, e.val % 4 ≠ 0 → rZ e = 1 ∨ rZ e = 2 ∨ rZ e = 5 ∨ rZ e = 6 ∨ rZ e = 9 ∨ rZ e = 10 := by decide +kernel
/-- Equal weights at 0 and `e`'s class: only the last two bits matter. -/
theorem wt_H {e : Lf} (h : e.val % 4 = 0) (τ ν : ℚ) : P512S.wt e τ τ ν = P512S.wt 0 τ τ ν := funext fun d => by
  unfold P512S.wt
  by_cases h0 : d = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0, if_neg h0, h]
    by_cases h1 : d = e
    · rw [if_pos h1, if_pos (Or.inl (by rw [h1]; exact h))]
    · rw [if_neg h1]; rfl
theorem wt_0 (τ ν : ℚ) : P512S.wt 0 1 τ ν = P512S.wt 0 1 τ ν := rfl
/-- Weights of the three forms of relation H and the two of relation D. -/
def ixF (f : Fm0) : ℕ := if f.t = 1233 / 1024 ∧ f.v = 1058 / 1024 then 0 else if f.t = 1256 / 1024 ∧ f.v = 1102 / 1024 then 1 else if f.t = 1353 / 1024 ∧ f.v = 1073 / 1024 then 2 else if f.t = 1179 / 1024 ∧ f.v = 1102 / 1024 then 3 else 4
/-- The numbers that the round 1 tables must have. -/
structure W1 (X : R1T) : Prop where
  kO : X.kO = 1382 / 1024
  kM : X.kM = 1434 / 1024
  kU : X.kU = 1229 / 1024
  kb : X.kb = 4
  kh : X.kh = 1229 / 1024
  fH : ∀ f ∈ X.fH, (f.k, f.t, f.v) = (3431 / 1024, 1233 / 1024, 1058 / 1024) ∨ (f.k, f.t, f.v) = (4, 1256 / 1024, 1102 / 1024) ∨ (f.k, f.t, f.v) = (4, 1353 / 1024, 1073 / 1024)
  fD : ∀ f ∈ X.fD, (f.k, f.t, f.v) = (4, 1179 / 1024, 1102 / 1024) ∨ (f.k, f.t, f.v) = (4, 1213 / 1024, 1073 / 1024)
def pF (l : List (Lf → List (List ℕ))) (f : Fm0) (e : Lf) : List (List ℕ) := l.getD (ixF f) (fun _ => []) e
theorem ixF_ok (f : Fm0) : (f.t = 1233 / 1024 → f.v = 1058 / 1024 → ixF f = 0) ∧ (f.t = 1256 / 1024 → f.v = 1102 / 1024 → ixF f = 1) ∧ (f.t = 1353 / 1024 → f.v = 1073 / 1024 → ixF f = 2) ∧ (f.t = 1179 / 1024 → f.v = 1102 / 1024 → ixF f = 3) ∧ (f.t = 1213 / 1024 → f.v = 1073 / 1024 → ixF f = 4) := by
  unfold ixF
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;> rw [a, b] <;> norm_num
end P512G

namespace P512V
open Finset P512S P512P P512K
/-! ### Rows and classes of leaves -/
/-- Packed rows: one leaf; two leaves. -/
def Rw1 (R : T2) (K : Tb3) : Prop := ∀ a b, a + b ≤ 28 → ∃ f : ℕ → ℕ, P512G.get 0 (P512G.get [] R (min a 8)) (a + b - min a 8) = P512K.pk B7 (P512G.tab (a + b + 1) f) ∧ ∀ x ≤ a + b, f x ≤ 2 ^ 64 ∧ 0 ≤ K a b x ∧ K a b x * 2 ^ 40 ≤ f x
def Rw2 (m : ℕ) (R : T2) (K : Tb4) : Prop := ∀ a b, a + b ≤ 28 → ∃ f : ℕ × ℕ → ℕ, P512G.get 0 (P512G.get [] R (min a 8)) (a + b - min a 8) = P512K.pk B7 (P512G.mp f (ix (a + b))) ∧
  ∀ x z, x + z ≤ a + b → f (x, z) ≤ m ∧ 0 ≤ K a b x z ∧ K a b x z * 2 ^ 40 ≤ f (x, z)
/-- `A` lists one literal for each class of the leaves `Cl`, with the size of the class. `R`: what a literal has to do with its table. -/
def Gd {α : Type} (R : α → Tb3 → Prop) (Cl : Finset L16) (F : L16 → Tb3) (A : List (ℕ × α)) : Prop :=
  ∃ Ks : List (ℕ × Tb3), (∀ G : Tb3 → ℚ, ∑ e ∈ Cl, G (F e) = (Ks.map fun t => (t.1 : ℚ) * G t.2).sum) ∧ List.Forall₂ (fun t k => t.1 = k.1 ∧ R t.2 k.2) A Ks

/-! ### The tables `V0` to `V4` that round 1 hands on -/
def KR (A : Ls0) (i : ℕ) : Tb3 := fun a b y => (rd3 (P512G.get [] A.K i) a b y : ℚ) / 2 ^ 40
/-- Its form, with the factor 2 of relation D. -/
noncomputable def Ei (S : St) (i : ℕ) : ℕ → ℕ → ℚ := ([E2 S, (G1 S).E, (G2 S).E, fun x y => 2 * (G1 S).E x y] : List (ℕ → ℕ → ℚ)).getD i fun x y => 2 * (G2 S).E x y
/-- All hits `y + y' ≤ q`, as `fP` and `fS` sum them. -/
def mgF (q : ℕ) (K : Tb3) (E : ℕ → ℕ → ℚ) (a b a' b' : ℕ) : ℚ := ∑ y' ∈ range (q + 1), ∑ y ∈ range (q - y' + 1), K a b y * K a' b' y' * E y y'
/-- The part of it that is closed. -/
def mgR (q : ℕ) (K : Tb3) (E : ℕ → ℕ → ℚ) (a b a' b' : ℕ) : ℚ := ∑ y' ∈ range (q + 1), ∑ y ∈ range (q - y' + 1), if y ≤ q - a' - b' ∧ y' ≤ q - a - b then K a b y * K a' b' y' * E y y' else 0
theorem KR_nn (A : Ls0) (i a b y : ℕ) : 0 ≤ KR A i a b y := by unfold KR; positivity
theorem Ei_nn (S : St) (i x y : ℕ) : 0 ≤ Ei S i x y := by
  unfold Ei
  rcases i with _ | _ | _ | _ | i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, E2, G1, G2, famQ] <;> positivity
end P512V
