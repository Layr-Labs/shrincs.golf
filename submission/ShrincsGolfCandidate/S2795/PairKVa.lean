import ShrincsGolfCandidate.S2795.PairEAll
import ShrincsGolfCandidate.S2795.PairKVd
import ShrincsGolfCandidate.S2795.PairKSb
/-! # What the literals of `PairKTb.lean` hold: statements (`PairKVa.lean`)

`Lr`, `P512G.L0`: the local tables that `table_pair_of` takes. `LcOk`: the literals for round 1 against these tables, scale `2 ^ 40`; proved in `PairKVb.lean` (`lc_ok : LcOk Lcr`).
Literals for round 0: `LcOK` and `LgOK` of `PairKZa.lean`, proved in `PairKVc.lean`. `Vi`: the tables `V0` to `V4`; closed by `ckV` (`PairKVe.lean`). -/
namespace P512V
open Finset P512S P512P P512K
/-- Local tables of round 1. -/
def Lr : L1T := ⟨P512G.t3 8 P512G.uK2O, P512G.t3 8 P512G.uK2V, P512G.t3 8 P512G.uW0, P512G.t3 8 P512G.uB0, P512G.t3 8 P512G.uB1, P512G.t3 8 P512G.uF0, P512G.t3 8 P512G.uF1, fun e => P512G.t3 8 (P512G.uH (P512G.rA e)),
  fun e => P512G.t3 8 (P512G.uD (P512G.rA e)), fun e => P512G.t4 8 (P512G.uT (P512G.rA e)), P512G.t4 8 P512G.uT8, fun e => P512G.t4 8 (P512G.uS (P512G.rA e)), P512G.t4 8 P512G.uS8, P512G.jT 8 29 P512G.uJ P512G.uJb⟩
theorem Lr_ok : Lr.Ok := ⟨P512G.r1_k2O, P512G.r1_k2V, P512G.r1_kw0, P512G.r1_be0, P512G.r1_be1, P512G.r1_f0, P512G.r1_f1, P512G.r1_KH, P512G.r1_KD, P512G.r1_TD, fun _ => P512G.r1_T8, P512G.r1_SD, fun _ => P512G.r1_S8, P512G.r1_J⟩
/-- `P512G.L0` has the laws of round 0. -/
theorem L0_all (D : Dt1) : P512G.L0.Ok 28 D.X := P512G.L0_ok ⟨rfl, rfl, rfl, rfl, rfl, by simp [Dt1.X], by simp [Dt1.X]⟩

/-! ### Rows and classes of leaves -/
/-- Packed rows: one leaf; two leaves. -/
def Rw1 (R : T2) (K : Tb3) : Prop := ∀ a b, a + b ≤ 28 → ∃ f : ℕ → ℕ, P512G.get 0 (P512G.get [] R (min a 8)) (a + b - min a 8) = P512K.pk B7 (P512G.tab (a + b + 1) f) ∧ ∀ x ≤ a + b, f x ≤ 2 ^ 64 ∧ 0 ≤ K a b x ∧ K a b x * 2 ^ 40 ≤ f x
def Rw2 (m : ℕ) (R : T2) (K : Tb4) : Prop := ∀ a b, a + b ≤ 28 → ∃ f : ℕ × ℕ → ℕ, P512G.get 0 (P512G.get [] R (min a 8)) (a + b - min a 8) = P512K.pk B7 (P512G.mp f (ix (a + b))) ∧
  ∀ x z, x + z ≤ a + b → f (x, z) ≤ m ∧ 0 ≤ K a b x z ∧ K a b x z * 2 ^ 40 ≤ f (x, z)
/-- `A` lists one literal for each class of the leaves `Cl`, with the size of the class. `R`: what a literal has to do with its table. -/
def Gd {α : Type} (R : α → Tb3 → Prop) (Cl : Finset L16) (F : L16 → Tb3) (A : List (ℕ × α)) : Prop :=
  ∃ Ks : List (ℕ × Tb3), (∀ G : Tb3 → ℚ, ∑ e ∈ Cl, G (F e) = (Ks.map fun t => (t.1 : ℚ) * G t.2).sum) ∧ List.Forall₂ (fun t k => t.1 = k.1 ∧ R t.2 k.2) A Ks

/-! ### The literals -/
/-- Round 1. -/
structure LcOk (A : Lc) : Prop where
  kO : Rw1 A.KO Lr.KO
  kV : Rw1 A.KV Lr.KV
  kH : Gd Rw1 E14 Lr.KH A.KH
  kD : Gd Rw1 E14 Lr.KD A.KD
  j : ∀ a a' c, a + a' + c ≤ 28 → ∃ f : ℕ → ℕ, P512G.get 0 (P512G.get [] (P512G.get [] A.J (min a 8)) (min a' 8)) (a + a' + c - min a 8 - min a' 8) = P512K.pk B7 (P512G.tab (a + a' + c + 1) f) ∧
    ∀ x ≤ a + a' + c, f x ≤ 2 ^ 64 ∧ 0 ≤ Lr.J a a' c x ∧ Lr.J a a' c x * 2 ^ 40 ≤ f x
  t : Rw2 (14 * 2 ^ 64) A.T fun a b x z => ∑ e ∈ E14, Lr.T e a b x z
  t8 : Rw2 (2 ^ 64) A.T8 Lr.T8
  s : Rw2 (14 * 2 ^ 64) A.S fun a b x z => ∑ e ∈ E14, Lr.S e a b x z
  s8 : Rw2 (2 ^ 64) A.S8 Lr.S8
  k1 : ∀ a b x, a + b ≤ 28 → x ≤ a + b → k1Q PD0.KT a b x ≤ rd3 A.K1 a b x / 2 ^ 40

/-! ### The tables `V0` to `V4` that round 1 hands on -/
/-- The raised table of form `i`, as the programs read it. `A` is `La q` (`PairKVd.lean`): `L0v` for loads 11 and 12, else `L0r`. -/
def KR (A : Ls0) (i : ℕ) : Tb3 := fun a b y => (rd3 (P512G.get [] A.K i) a b y : ℚ) / 2 ^ 40
/-- Its form, with the factor 2 of relation D. -/
noncomputable def Ei (S : St) (i : ℕ) : ℕ → ℕ → ℚ := ([E2 S, (G1 S).E, (G2 S).E, fun x y => 2 * (G1 S).E x y] : List (ℕ → ℕ → ℚ)).getD i fun x y => 2 * (G2 S).E x y
/-- All hits `y + y' ≤ q`, as `fP` and `fS` sum them. -/
def mgF (q : ℕ) (K : Tb3) (E : ℕ → ℕ → ℚ) (a b a' b' : ℕ) : ℚ := ∑ y' ∈ range (q + 1), ∑ y ∈ range (q - y' + 1), K a b y * K a' b' y' * E y y'
/-- The part of it that is closed. -/
def mgR (q : ℕ) (K : Tb3) (E : ℕ → ℕ → ℚ) (a b a' b' : ℕ) : ℚ := ∑ y' ∈ range (q + 1), ∑ y ∈ range (q - y' + 1), if y ≤ q - a' - b' ∧ y' ≤ q - a - b then K a b y * K a' b' y' * E y y' else 0
/-- **`D.V0 = Vi q S 0`, ..., `D.V4 = Vi q S 4`.** -/
noncomputable def Vi (q : ℕ) (S : St) (i : ℕ) : Tb4 := mgR q (KR (La q) i) (Ei S i)
theorem KR_nn (A : Ls0) (i a b y : ℕ) : 0 ≤ KR A i a b y := by unfold KR; positivity
theorem Ei_nn (S : St) (i x y : ℕ) : 0 ≤ Ei S i x y := by
  unfold Ei
  rcases i with _ | _ | _ | _ | i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, E2, G1, G2, famQ] <;> positivity
/-- For round 0: the closed part is at most the whole. -/
theorem Vi_le (q : ℕ) (S : St) (i a b a' b' : ℕ) : 0 ≤ Vi q S i a b a' b' ∧ Vi q S i a b a' b' ≤ mgF q (KR (La q) i) (Ei S i) a b a' b' := by
  have p : ∀ y y', 0 ≤ KR (La q) i a b y * KR (La q) i a' b' y' * Ei S i y y' := fun y y' => mul_nonneg (mul_nonneg (KR_nn _ _ _ _ _) (KR_nn _ _ _ _ _)) (Ei_nn _ _ _ _)
  unfold Vi mgR mgF
  refine ⟨sum_nonneg fun y' _ => sum_nonneg fun y _ => ?_, sum_le_sum fun y' _ => sum_le_sum fun y _ => ?_⟩ <;> split_ifs
  exacts [p _ _, le_rfl, le_rfl, p _ _]
end P512V
