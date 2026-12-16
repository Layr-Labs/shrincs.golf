-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKSc
/-! # Round 0 of the pair table, kernel program: what is to be proved (`PairKZa.lean`)

`LcOK`, `LgOK`: the literals of `Ls0` and `Lg0` bound the local tables. `OuOK`: what round 1 hands over. Main theorem: `run2_ok` in `PairKZf.lean`. -/
namespace P512Z
open P512S Finset PowerSeries P512P P512K
open P512G hiding cond_ble an_eq
open scoped Nat
set_option exponentiation.threshold 100000
/-- Series of one leaf, for each number of hits `x`: scale `2 ^ 56`, 29 slots. -/
def Ser (A : List ℕ) (L : ℕ → ℕ → ℚ) : Prop := ∀ x ≤ 28, PP B9 28 (2 ^ 80) (2 ^ 56) (get 0 A x) (aS L x)
/-- Two leaves of one group. -/
def Two (T : P512K.T2) (F : Tb3) : Prop := ∀ x z, x + z ≤ 28 → PP B9 28 (2 ^ 84) (2 ^ 56) (get 0 (get [] T x) z) (tS F x z)
/-- The same by `N`, `x`, with `z` in the slots, scale `2 ^ 40`. -/
def Mat (T : P512K.T2) (F : Tb3) : Prop := ∀ N x, x ≤ N → N ≤ 28 → ∃ f : ℕ → ℕ, get 0 (get [] T N) x = pk B7 (tab (N + 1) f) ∧ ∀ z ≤ N, f z ≤ 2 ^ 66 ∧ (x + z ≤ N → F N x z * 2 ^ 40 ≤ f z)
/-- The leaves `s` fall into the classes of the list `G` (multiplicity, series): `c e` is the class of `e`. -/
def Cls (s : Finset L16) (G : List (ℕ × List ℕ)) (F : L16 → ℕ → ℕ → ℚ) : Prop :=
  ∃ c : L16 → ℕ, (∀ e ∈ s, c e < G.length ∧ Ser (get (0, []) G (c e)).2 (F e)) ∧ ∀ j < G.length, (s.filter fun e => c e = j).card ≤ (get (0, []) G j).1
def cH : Finset L16 := univ.filter fun e => e.val % 4 = 0
def cD : Finset L16 := univ.filter fun e => ¬ e.val % 4 = 0
/-- Leaves of form `i`. -/
def lv (i : ℕ) : Finset L16 := if i < 3 then cH else cD
/-- Form `i` of `D.X`, `i < 5`. -/
def fo (D : Dt1) (i : ℕ) : Fm0 := (D.X.fH ++ D.X.fD).getD i ⟨fun _ _ _ _ => 0, 0, 0, 0⟩
/-- Literals of round 1 as tables. -/
def kQ (K : P512K.T3) (a b y : ℕ) : ℚ := (rd3 K a b y : ℚ) / 2 ^ 40
def eQ (E : P512K.T2) (s y y' : ℕ) : ℚ := ((get 0 (get [] E y) y' : ℕ) : ℚ) / 2 ^ s
def uQ (U : List P512K.T3) (e a a' c H : ℕ) : ℚ := ((get 0 (get [] (get [] (get [] U (min a 8)) (min a' 8)) (a + a' + c - min a 8 - min a' 8)) H : ℕ) : ℚ) / 2 ^ e
/-- A merge form over all hit numbers `y + y' ≤ q`. -/
def mq (q : ℕ) (K : Tb3) (E : ℕ → ℕ → ℚ) (a b a' b' : ℕ) : ℚ := ∑ y' ∈ range (q + 1), ∑ y ∈ range (q - y' + 1), E y y' * K a b y * K a' b' y'
/-- It is at least `mg2`. -/
theorem mg2_le {q : ℕ} {K K' : Tb3} {E : ℕ → ℕ → ℚ} {a b a' b' : ℕ} (h : a + b + (a' + b') ≤ q) (k0 : ∀ a b y, a + b ≤ q → y ≤ a + b → 0 ≤ K a b y ∧ K a b y ≤ K' a b y) (k1 : ∀ a b y, 0 ≤ K' a b y) (e0 : ∀ y y', 0 ≤ E y y') :
    mg2 K E a b a' b' ≤ mq q K' E a b a' b' := by
  unfold mg2 mq
  rw [sum_comm]
  refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_mono (show a' + b' + 1 ≤ q + 1 by omega)) fun z _ _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (e0 _ _) (k1 _ _ _)) (k1 _ _ _))
  have hz := mem_range.mp hz
  refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_mono (show a + b + 1 ≤ q - z + 1 by omega)) fun y _ _ => mul_nonneg (mul_nonneg (e0 _ _) (k1 _ _ _)) (k1 _ _ _))
  have hx := mem_range.mp hx
  obtain ⟨p, r⟩ := k0 a b x (by omega) (by omega); obtain ⟨p', r'⟩ := k0 a' b' z (by omega) (by omega)
  rw [mul_comm, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left r (e0 _ _)) r' p' (mul_nonneg (e0 _ _) (k1 _ _ _))
/-- Form `f` is at most `m` times the form of the literals `K` (scale `2 ^ 40`) and `E` (scale `2 ^ s`). -/
def VOk (q : ℕ) (f : Fm0) (K : P512K.T3) (E : P512K.T2) (m s : ℕ) : Prop := ∀ a b a' b', a + b + a' + b' ≤ q → f.V a b a' b' ≤ m * mq q (kQ K) (eQ E s) a b a' b'

/-- Local literals that do not depend on `g`. -/
structure LcOK (L : R0T) (D : Dt1) (L0 : Ls0) : Prop where
  K : ∀ i < 5, bd3 (2 ^ 60) (get [] L0.K i) = true
  S : ∀ i < 5, Two (get [] L0.S i) fun N x z => ∑ e ∈ (lv i).erase 0, L.FS (fo D i) e N x z
  SH : Mat L0.SH fun N x z => ∑ e ∈ cH.erase 0, L.PS e N x z
  SD : Mat L0.SD fun N x z => ∑ e ∈ cD.erase 0, L.PS e N x z
/-- Local literals for `g` owners in a group. `J` is `Ls0.J`. -/
structure LgOK (L : R0T) (D : Dt1) (J : List ℕ) (g : ℕ) (G : Lg0) : Prop where
  K2 : Ser G.K2 (Lg g L.K2)
  J : g ≠ 1 → Ser J (Lj g L.J)
  KU : Ser G.KU (Lg g L.KU)
  FP : ∀ i < 5, Cls ((lv i).erase 0) (get [] G.FP i) fun e => Lg g (L.FP (fo D i) e)
  FQ : ∀ i < 5, Cls (lv i) (get [] G.FQ i) fun e => Lg g (L.FQ (fo D i) e)
  PPH : Cls (cH.erase 0) G.PPH fun e => Lg g (L.PP e)
  PPD : Cls (cD.erase 0) G.PPD fun e => Lg g (L.PP e)
  PQH : Cls cH G.PQH fun e => Lg g (L.PQ e)
  PQD : Cls cD G.PQD fun e => Lg g (L.PQ e)
/-- What round 1 hands over. -/
structure OuOK (q : ℕ) (S : St) (L0 : Ls0) (o : Out) (D : Dt1) : Prop where
  MO : ∀ a b h, a + b + h ≤ q → D.MO a b h ≤ tabQ o.MO (S.eO + 40) a b h
  MT : ∀ a b h, a + b + h ≤ q → D.MT a b h ≤ tabQ o.MT (S.eV + 40) a b h
  U : ∀ a a' c H, a + a' + c + H ≤ q → D.U a a' c H ≤ uQ o.U (S.eV + 40) a a' c H
  V0 : VOk q (fo D 0) (get [] L0.K 0) S.E 1048577 (S.eE + 20)
  V1 : VOk q (fo D 1) (get [] L0.K 1) S.n1.E 1 (2 * S.h1)
  V2 : VOk q (fo D 2) (get [] L0.K 2) S.n2.E 1 (2 * S.h2)
  V3 : VOk q (fo D 3) (get [] L0.K 3) S.n1.E 2 (2 * S.h1)
  V4 : VOk q (fo D 4) (get [] L0.K 4) S.n2.E 2 (2 * S.h2)
  PH : D.PH = tabQ o.PH S.eY
  PD : D.PD = tabQ o.PD S.eY
  bE : bd2 (2 ^ 112) S.E = true
  b1 : bd2 (2 ^ 112) S.n1.E = true
  b2 : bd2 (2 ^ 112) S.n2.E = true
  bH : bd3 (2 ^ 70) o.PH = true
  /-- `496 ^ 28 * 2 ^ 70` is more than a slot of `2 ^ 320`. -/
  bD : bd3 (2 ^ 69) o.PD = true
end P512Z
