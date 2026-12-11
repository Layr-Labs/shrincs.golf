import ShrincsGolfCandidate.S2795.PairR0Far
/-!
# Round 0 of the pair certificate (16 leaves, code (4,6,8,8)/9): model, local tables, bound (`R0Def.lean`)

First owner `(w, e)`: `w < n` (`n = 16` or `32`, twice the parameter `go`) is the group, `e < g` the owner inside the group.
16, 32, 64 first owners: `(go, g) = (8, 1), (16, 1), (16, 2)`. The owner number is `w + n * e`. Next owner: `(w, x)`, `x` the leaf.
-/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open Finset

abbrev Own0 (n g : ℕ) := Fin n × Fin g
/-- Move to round 1. -/
def nx0 {n g : ℕ} (t : Own0 n g) (x : L16) : Own1 n := (t.1, x)
def WL0 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 1, 8), (0, 0, 1, 8), (0, 0, 1, 8), (0, 0, 1, 8), (0, 0, 1, 8), (0, 0, 2, 7), (0, 0, 2, 7), (0, 0, 2, 7), (0, 0, 3, 6), (0, 0, 3, 6), (0, 0, 4, 5), (0, 0, 4, 5), (0, 0, 5, 4), (0, 0, 5, 4), (0, 0, 6, 3), (0, 0, 6, 3), (0, 0, 7, 2), (0, 0, 7, 2), (0, 0, 7, 2), (0, 0, 8, 1), (0, 0, 8, 1), (0, 0, 8, 1), (0, 0, 8, 1), (0, 0, 8, 1), (0, 0, 8, 1), (0, 1, 0, 8), (0, 1, 0, 8), (0, 1, 0, 8), (0, 1, 0, 8), (0, 1, 0, 8), (0, 1, 1, 7), (0, 1, 1, 7), (0, 1, 1, 7), (0, 1, 2, 6), (0, 1, 2, 6), (0, 1, 3, 5), (0, 1, 4, 4), (0, 1, 5, 3), (0, 1, 6, 2), (0, 1, 6, 2), (0, 1, 7, 1), (0, 1, 7, 1), (0, 1, 7, 1), (0, 1, 8, 0), (0, 1, 8, 0), (0, 1, 8, 0), (0, 1, 8, 0), (0, 1, 8, 0), (0, 2, 0, 7), (0, 2, 0, 7), (0, 2, 0, 7), (0, 2, 1, 6), (0, 2, 1, 6), (0, 2, 2, 5), (0, 2, 3, 4), (0, 2, 4, 3), (0, 2, 5, 2), (0, 2, 6, 1), (0, 2, 6, 1), (0, 2, 7, 0), (0, 2, 7, 0), (0, 2, 7, 0), (0, 3, 0, 6), (0, 3, 0, 6), (0, 3, 1, 5), (0, 3, 1, 5), (0, 3, 2, 4), (0, 3, 3, 3), (0, 3, 4, 2), (0, 3, 5, 1), (0, 3, 6, 0), (0, 3, 6, 0), (0, 4, 0, 5), (0, 4, 0, 5), (0, 4, 1, 4), (0, 4, 2, 3), (0, 4, 3, 2), (0, 4, 4, 1), (0, 4, 5, 0), (0, 4, 5, 0), (0, 5, 0, 4), (0, 5, 0, 4), (0, 5, 1, 3), (0, 5, 1, 3), (0, 5, 2, 2), (0, 5, 3, 1), (0, 5, 3, 1), (0, 5, 4, 0), (0, 5, 4, 0), (0, 6, 0, 3), (0, 6, 0, 3), (0, 6, 0, 3), (0, 6, 1, 2), (0, 6, 1, 2), (0, 6, 2, 1), (0, 6, 2, 1), (0, 6, 3, 0), (0, 6, 3, 0), (0, 6, 3, 0), (1, 0, 0, 8), (1, 0, 0, 8), (1, 0, 0, 8), (1, 0, 0, 8), (1, 0, 0, 8), (1, 0, 1, 7), (1, 0, 1, 7), (1, 0, 2, 6), (1, 0, 2, 6), (1, 0, 3, 5), (1, 0, 4, 4), (1, 0, 5, 3), (1, 0, 6, 2), (1, 0, 6, 2), (1, 0, 7, 1), (1, 0, 7, 1), (1, 0, 8, 0), (1, 0, 8, 0), (1, 0, 8, 0), (1, 0, 8, 0), (1, 0, 8, 0), (1, 1, 0, 7), (1, 1, 0, 7), (1, 1, 1, 6), (1, 1, 2, 5), (1, 1, 3, 4), (1, 1, 4, 3), (1, 1, 5, 2), (1, 1, 6, 1), (1, 1, 7, 0), (1, 1, 7, 0), (1, 2, 0, 6), (1, 2, 0, 6), (1, 2, 1, 5), (1, 2, 2, 4), (1, 2, 3, 3), (1, 2, 4, 2), (1, 2, 5, 1), (1, 2, 6, 0), (1, 3, 0, 5), (1, 3, 1, 4), (1, 3, 2, 3), (1, 3, 3, 2), (1, 3, 4, 1), (1, 3, 5, 0), (1, 4, 0, 4), (1, 4, 1, 3), (1, 4, 2, 2), (1, 4, 3, 1), (1, 4, 4, 0), (1, 5, 0, 3), (1, 5, 1, 2), (1, 5, 2, 1), (1, 5, 3, 0), (1, 6, 0, 2), (1, 6, 0, 2), (1, 6, 1, 1), (1, 6, 1, 1), (1, 6, 2, 0), (1, 6, 2, 0), (2, 0, 0, 7), (2, 0, 0, 7), (2, 0, 0, 7), (2, 0, 1, 6), (2, 0, 2, 5), (2, 0, 3, 4), (2, 0, 4, 3), (2, 0, 5, 2), (2, 0, 6, 1), (2, 0, 7, 0), (2, 0, 7, 0), (2, 1, 0, 6), (2, 1, 0, 6), (2, 1, 1, 5), (2, 1, 2, 4), (2, 1, 3, 3), (2, 1, 4, 2), (2, 1, 5, 1), (2, 1, 6, 0), (2, 2, 0, 5), (2, 2, 1, 4), (2, 2, 2, 3), (2, 2, 3, 2), (2, 2, 4, 1), (2, 2, 5, 0), (2, 3, 0, 4), (2, 3, 1, 3), (2, 3, 2, 2), (2, 3, 3, 1), (2, 3, 4, 0), (2, 4, 0, 3), (2, 4, 1, 2), (2, 4, 2, 1), (2, 4, 3, 0), (2, 5, 0, 2), (2, 5, 1, 1), (2, 5, 2, 0), (2, 6, 0, 1), (2, 6, 0, 1), (2, 6, 1, 0), (2, 6, 1, 0), (3, 0, 0, 6), (3, 0, 0, 6), (3, 0, 1, 5), (3, 0, 2, 4), (3, 0, 3, 3), (3, 0, 4, 2), (3, 0, 5, 1), (3, 0, 6, 0), (3, 0, 6, 0), (3, 1, 0, 5), (3, 1, 1, 4), (3, 1, 2, 3), (3, 1, 3, 2), (3, 1, 4, 1), (3, 1, 5, 0), (3, 2, 0, 4), (3, 2, 1, 3), (3, 2, 2, 2), (3, 2, 3, 1), (3, 2, 4, 0), (3, 3, 0, 3), (3, 3, 1, 2), (3, 3, 2, 1), (3, 3, 3, 0), (3, 4, 0, 2), (3, 4, 1, 1), (3, 4, 2, 0), (3, 5, 0, 1), (3, 5, 1, 0), (3, 6, 0, 0), (3, 6, 0, 0), (4, 0, 0, 5), (4, 0, 0, 5), (4, 0, 1, 4), (4, 0, 2, 3), (4, 0, 3, 2), (4, 0, 4, 1), (4, 0, 5, 0), (4, 0, 5, 0), (4, 1, 0, 4), (4, 1, 1, 3), (4, 1, 2, 2), (4, 1, 3, 1), (4, 1, 4, 0), (4, 2, 0, 3), (4, 2, 1, 2), (4, 2, 2, 1), (4, 2, 3, 0), (4, 3, 0, 2), (4, 3, 1, 1), (4, 3, 2, 0), (4, 4, 0, 1), (4, 4, 1, 0), (4, 5, 0, 0), (4, 5, 0, 0)]
abbrev Wd0 := Fin 255
def dig0 (w : Wd0) : Fin 4 → ℕ := let t := WL0.getD w.val (0, 0, 0, 0); ![t.1, t.2.1, t.2.2.1, t.2.2.2]
instance : Nonempty Wd0 := ⟨0⟩

section
attribute [local instance 10] Classical.propDecidable
/-- Coverage rule, as `covZ1`. -/
def covZ0 {Z : Type} (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Wd0) (w : Wd0) : Prop :=
  (∀ j : Fin 4, (∃ i : M, agree1 j l (r i) ∧ (¬ agree1 (j + 1) l (r i) ∨ dig0 w j ≤ dig0 (v i) j)) ∨
      ∀ x : L16, agree1 j l x → ¬ agree1 (j + 1) l x → ∃ i, r i = x) ∧
    (M.Nonempty ∨ ∃ i, r i = l)
noncomputable def frZ0 {Z : Type} (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Wd0) : ℚ :=
  umean Wd0 fun w => if covZ0 M l r v w then 1 else 0
noncomputable def pz0 {Z : Type} [DecidableEq Z] (M : Finset Z) (l : L16) (r : Z → L16) : ℚ := umean (M → Wd0) fun v => frZ0 M l r v
noncomputable def pz02 {Z : Type} [DecidableEq Z] (M : Finset Z) (l m : L16) (r : Z → L16) : ℚ := umean (M → Wd0) fun v => frZ0 M l r v * frZ0 M m r v
end

variable {I : Type} [Fintype I] [DecidableEq I] {n g : ℕ}
/-- Same group. -/
def c0G (p : I → Own0 n g) (t : Own0 n g) : Finset I := univ.filter fun i => (p i).1 = t.1
def own0 (p : I → Own0 n g) (t : Own0 n g) : Finset (c0G p t) := univ.filter fun i => p i.val = t
noncomputable def frc0 (p : I → Own0 n g) (t : Own0 n g) (l : L16) (r : I → L16) (v : I → Wd0) : ℚ :=
  frZ0 (own0 p t) l (fun i => r i.val) fun i => v i.val.val

/-- **Round 0 for two targets**: mean over the signatures (first owner, leaf, word) and over the first owner and leaf of `t`, sum over those of `t'`.
`Φ` is the value of the later rounds for another first step, `Ψ` for the same first step (only later paths of `t'` that differ from those of `t`). -/
noncomputable def pairRound0 (g : ℕ) (Φ : (I → Own1 n) → Own1 n → Own1 n → ℚ) (Ψ : (I → Own1 n) → Own1 n → ℚ) : ℚ :=
  umean (I → Own0 n g) fun p => umean (I → L16) fun r => umean (I → Wd0) fun v => umean (Own0 n g) fun t => umean L16 fun l => ∑ t' : Own0 n g, ∑ m : L16,
    frc0 p t l r v * frc0 p t' m r v * if t' = t ∧ m = l then Ψ (fun i => nx0 (p i) (r i)) (nx0 t l) else Φ (fun i => nx0 (p i) (r i)) (nx0 t l) (nx0 t' m)

/-! ### Local tables. Leaves are read relative to the leaf of the target (xor). `e` is the leaf of the other target. -/
/-- Weight of a leaf: 1 at the target, `ke` at `e`, `τ` at the other leaves with the same two low bits as the target or as `e`, `ν` elsewhere. -/
def wt (e : L16) (ke τ ν : ℚ) (d : L16) : ℚ := if d = 0 then 1 else if d = e then ke else if d.val % 4 = 0 ∨ d.val % 4 = e.val % 4 then τ else ν

/-- One target. -/
def T1OK (q : ℕ) (w : L16 → ℚ) (K : Tb3) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) (x : ℕ),
  Fintype.card Z ≤ q → x ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x then pz0 M l r * ∏ i, w (dx l (r i)) else 0) ≤
    K M.card (Fintype.card Z - M.card) x
/-- One owner, one leaf, two words. -/
def T2OK (q : ℕ) (w : L16 → ℚ) (K : Tb3) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) (x : ℕ),
  Fintype.card Z ≤ q → x ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x then pz02 M l l r * ∏ i, w (dx l (r i)) else 0) ≤
    K M.card (Fintype.card Z - M.card) x
/-- Two owners of one group, one leaf. -/
def TGOK (q : ℕ) (w : L16 → ℚ) (J : Tb4) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M M' : Finset Z) (l : L16) (x : ℕ), Disjoint M M' →
  Fintype.card Z ≤ q → x ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x then pz0 M l r * pz0 M' l r * ∏ i, w (dx l (r i)) else 0) ≤
    J M.card M'.card (Fintype.card Z - M.card - M'.card) x
/-- One owner that signed for the whole group, leaves `l` and `l xor e`: `T N x z`. -/
def TLOK (q : ℕ) (e : L16) (w : L16 → ℚ) (T : Tb3) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16) (x z : ℕ), Fintype.card Z ≤ q → x + z ≤ Fintype.card Z →
  (umean (Z → L16) fun r => if hs univ {l} r = x ∧ hs univ {dx l e} r = z then pz02 univ l (dx l e) r * ∏ i, w (dx l (r i)) else 0) ≤ T (Fintype.card Z) x z

/-- The `N` signatures of a group fall to its `g` owners at random. -/
def Lg (g : ℕ) (K : Tb3) (N x : ℕ) : ℚ := bin N (1 / g) ((g - 1) / g) fun m => K m (N - m) x
def Lj (g : ℕ) (J : Tb4) (N x : ℕ) : ℚ := tri N (1 / g) (1 / g) ((g - 2) / g) fun m m' => J m m' (N - m - m') x

/-! ### What round 1 gives -/
structure R1T where
  MO : Tab
  MT : Tab
  U : Tb4
  fH : List Fm0
  fD : List Fm0
  PH : Tab
  PD : Tab
  kO : ℚ
  kM : ℚ
  kU : ℚ
  kb : ℚ
  kh : ℚ
def R1T.fs (X : R1T) (e : L16) : List Fm0 := if e.val % 4 = 0 then X.fH else X.fD
def R1T.P (X : R1T) (e : L16) : Tab := if e.val % 4 = 0 then X.PH else X.PD
/-- An own signature in class `h` counts for both targets (relation H) or for one (relation D). -/
def R1T.kk (X : R1T) (e : L16) : ℚ := if e.val % 4 = 0 then X.kh ^ 2 else X.kh
structure R1T.Ok (q : ℕ) (X : R1T) : Prop where
  o : HClo q X.kO X.MO
  m : HClo q X.kM X.MT
  u0 : ∀ a a' c H, a + a' + c + H ≤ q → 0 ≤ X.U a a' c H
  uc : ∀ a a' c H, a + a' + c + H + 1 ≤ q → X.U a a' c (H + 1) ≤ X.kU * X.U a a' c H
  ku : 0 ≤ X.kU
  f : ∀ e, ∀ f ∈ X.fs e, f.Ok q
  b : ∀ e, YClo q X.kb (X.P e)
  h : ∀ e, HClo q X.kh (X.P e)
/-- The bounds that `r1_M`, `r1_P2`, `r1_H` and `r1_D` give for the value `Φ` (part `Ψ`: same owner, `t'` different from `t`). -/
structure Val1 (q : ℕ) (X : R1T) (Φ : (I → Own1 n) → Own1 n → Own1 n → ℚ) (Ψ : (I → Own1 n) → Own1 n → ℚ) : Prop where
  o : ∀ p t, Ψ p t ≤ X.MO (s1A p t) (s1B p t) (s1H p t)
  m : ∀ p t, Φ p t t ≤ X.MT (s1A p t) (s1B p t) (s1H p t)
  u : ∀ p t t', t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2 → t ≠ t' → Φ p t t' ≤ X.U (s1A p t) (s1A p t') ((c1G p t).card - s1A p t - s1A p t') (s1H p t)
  h : ∀ p t t', t.2.val % 4 = t'.2.val % 4 → ¬ (t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2) → Φ p t t' ≤
    (X.fH.map fun f => f.V (s1A p t) (s1B p t) (s1A p t') (s1B p t') * f.t ^ ((c1L p t).card - (c1G p t).card - (c1G p t').card) * f.v ^ (q - (c1L p t).card)).sum +
      X.PH (s1A p t) (s1B p t) ((c1L p t).card - (c1G p t).card - (c1G p t').card) * X.PH (s1A p t') (s1B p t') ((c1L p t).card - (c1G p t).card - (c1G p t').card)
  d : ∀ p t t', t.2.val % 4 ≠ t'.2.val % 4 → Φ p t t' ≤
    (X.fD.map fun f => f.V (s1A p t) (s1B p t) (s1A p t') (s1B p t') * f.t ^ (s1H p t + s1H p t') * f.v ^ (q - (c1L p t).card - (c1L p t').card)).sum +
      X.PD (s1A p t) (s1B p t) (s1H p t) * X.PD (s1A p t') (s1B p t') (s1H p t')

/-- Local tables of round 0: relations S (same group), P (same parity), Q (other parity). -/
structure R0T where
  K2 : Tb3
  J : Tb4
  KU : Tb3
  FS : Fm0 → L16 → Tb3
  FP : Fm0 → L16 → Tb3
  FQ : Fm0 → L16 → Tb3
  PS : L16 → Tb3
  PP : L16 → Tb3
  PQ : L16 → Tb3
structure R0T.Ok (q : ℕ) (X : R1T) (L : R0T) : Prop where
  k2 : T2OK q (wt 0 1 X.kO 1) L.K2
  j : TGOK q (wt 0 1 X.kM 1) L.J
  ku : T1OK q (wt 0 1 X.kU 1) L.KU
  fs : ∀ e, e ≠ 0 → ∀ f ∈ X.fs e, TLOK q e (wt e 1 f.t f.v) (L.FS f e)
  fp : ∀ e, e ≠ 0 → ∀ f ∈ X.fs e, T1OK q (wt e f.k f.t f.v) (L.FP f e)
  fq : ∀ e, ∀ f ∈ X.fs e, T1OK q (wt e f.t f.t f.v) (L.FQ f e)
  ps : ∀ e, e ≠ 0 → TLOK q e (wt e 1 (X.kk e) 1) (L.PS e)
  pp : ∀ e, e ≠ 0 → T1OK q (wt e X.kb (X.kk e) 1) (L.PP e)
  pq : ∀ e, T1OK q (wt e (X.kk e) (X.kk e) 1) (L.PQ e)

/-! ### The bound -/
/-- Sum over the sizes `N` (and `M`) of the own groups. -/
def bin1 (q : ℕ) (B : ℕ → ℚ) : ℚ := ∑ N ∈ range (q + 1), (q.choose N : ℚ) * B N
def bin2 (q : ℕ) (B : ℕ → ℕ → ℚ) : ℚ := ∑ N ∈ range (q + 1), (q.choose N : ℚ) * ∑ M ∈ range (q - N + 1), ((q - N).choose M : ℚ) * B N M
/-- One leaf in one group, two leaves in one group, two groups. `1 / n` is the chance of a group. -/
def dB (q n : ℕ) (L : ℕ → ℕ → ℚ) (F : ℕ → ℕ → ℚ) (N : ℕ) : ℚ := (1 / n) ^ N * ∑ x ∈ range (N + 1), L N x * F x (q - N)
def tB (q n : ℕ) (T : Tb3) (F : ℕ → ℕ → ℕ → ℚ) (N : ℕ) : ℚ := (1 / n) ^ N * ∑ x ∈ range (N + 1), ∑ z ∈ range (N - x + 1), T N x z * F x z (q - N)
def pB (q n : ℕ) (L : ℕ → ℕ → ℚ) (F : ℕ → ℕ → ℕ → ℚ) (N M : ℕ) : ℚ :=
  (1 / n) ^ (N + M) * ∑ x ∈ range (N + 1), ∑ z ∈ range (M + 1), L N x * L M z * F x z (q - N - M)

/-- Value M after `R` other signatures; value P2. A cell is (group, leaf): `D = 32 go` cells. -/
def mF (go : ℚ) (M : Tab) (x R : ℕ) : ℚ := tri R ((go - 1) / (32 * go)) ((7 * go - 3) / (32 * go)) ((32 * go - 16 - (go - 1) - (7 * go - 3)) / (32 * go)) (M x)
def uF (go : ℚ) (U : Tb4) (x z R : ℕ) : ℚ := tri R ((go - 2) / (32 * go)) ((7 * go - 6) / (32 * go)) ((32 * go - 32 - (go - 2) - (7 * go - 6)) / (32 * go)) (U x z)
/-- Cells of the other groups: `b` for each next group; `cc` common class `h` (relation H) or `h` for each target (relation D). `w` own groups. -/
structure Cel where
  w : ℚ
  b : ℚ
  cc : ℚ
  h : ℚ
def Cel.c (c : Cel) (e : L16) : ℚ := if e.val % 4 = 0 then c.cc else 0
def Cel.d (c : Cel) (e : L16) : ℚ := if e.val % 4 = 0 then 0 else c.h
def Cel.o (c : Cel) (go : ℚ) (e : L16) : ℚ := 32 * go - 16 * c.w - 2 * c.b - c.c e - 2 * c.d e
def celS (go : ℚ) : Cel := ⟨1, go - 1, 6 * go - 2, 7 * go - 3⟩
def celP (go : ℚ) : Cel := ⟨2, go - 2, 6 * go - 4, 7 * go - 6⟩
def celQ (go : ℚ) : Cel := ⟨2, go - 1, 6 * go - 6, 7 * go - 7⟩
def fF (go : ℚ) (c : Cel) (e : L16) (f : Fm0) (x z R : ℕ) : ℚ := fmV f (32 * go) c.b (c.c e + 2 * c.d e) (c.o go e) x z R
def pF (go : ℚ) (c : Cel) (e : L16) (P : Tab) (x z R : ℕ) : ℚ := prV (P x) (P z) (32 * go) (2 * c.b + 2 * c.d e + c.o go e) c.b (c.d e) (c.c e) R

/-- Leaves `l` and `l xor e` in one group; in two groups. -/
def selfE (q go : ℕ) (X : R1T) (L : R0T) (e : L16) : ℚ :=
  ((X.fs e).map fun f => bin1 q (tB q (go * 2) (L.FS f e) (fF go (celS go) e f))).sum + bin1 q (tB q (go * 2) (L.PS e) (pF go (celS go) e (X.P e)))
def pairE (q go g : ℕ) (X : R1T) (c : Cel) (F : Fm0 → L16 → Tb3) (P : L16 → Tb3) (e : L16) : ℚ :=
  ((X.fs e).map fun f => bin2 q (pB q (go * 2) (Lg g (F f e)) (fF go c e f))).sum + bin2 q (pB q (go * 2) (Lg g (P e)) (pF go c e (X.P e)))
/-- **Round 0**, load `q`, `2 go` groups of `g` first owners. -/
def r0B (q go g : ℕ) (X : R1T) (L : R0T) : ℚ :=
  bin1 q (dB q (go * 2) (Lg g L.K2) (mF go X.MO)) + (g - 1) * bin1 q (dB q (go * 2) (Lj g L.J) (mF go X.MT)) + g * ∑ e ∈ univ.erase 0, selfE q go X L e +
  (go - 1) * g * (bin2 q (pB q (go * 2) (Lg g L.KU) (uF go X.U)) + ∑ e ∈ univ.erase 0, pairE q go g X (celP go) L.FP L.PP e) +
  go * g * ∑ e, pairE q go g X (celQ go) L.FQ L.PQ e
end P512S
