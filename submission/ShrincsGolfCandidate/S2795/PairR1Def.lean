import ShrincsGolfCandidate.S2795.PairR1Tools
/-!
# Round 1 of the pair certificate (16 leaves, code (6,7,7,4)/9): model, local tables, values (`R1Def.lean`)

Owner `(u, x)`: `u < n` (`n = 16` or `32`, twice the parameter `go`), `x` the leaf of round 0. Group: parity of `u` and `x`.
The next owner has the nine bits (parity of `u`, `x`, `y`), read as three octal digits by the middle rounds.
-/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open Finset

abbrev L16 := Fin 16
abbrev Own1 (n : ℕ) := Fin n × L16
/-- Move to round 2. -/
def nx1 {n : ℕ} (t : Own1 n) (y : L16) : Owner :=
  (⟨t.1.val % 2 * 4 + t.2.val / 4, by omega⟩, ⟨t.2.val % 4 * 2 + y.val / 8, by omega⟩, ⟨y.val % 8, by omega⟩)
def WL1 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 5, 4), (0, 0, 5, 4), (0, 0, 6, 3), (0, 0, 6, 3), (0, 0, 7, 2), (0, 0, 7, 2), (0, 0, 7, 2), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 5, 3), (0, 1, 5, 3), (0, 1, 6, 2), (0, 1, 6, 2), (0, 1, 7, 1), (0, 1, 7, 1), (0, 1, 7, 1), (0, 2, 3, 4), (0, 2, 4, 3), (0, 2, 5, 2), (0, 2, 6, 1), (0, 2, 6, 1), (0, 2, 7, 0), (0, 2, 7, 0), (0, 2, 7, 0), (0, 3, 2, 4), (0, 3, 3, 3), (0, 3, 4, 2), (0, 3, 5, 1), (0, 3, 6, 0), (0, 3, 6, 0), (0, 4, 1, 4), (0, 4, 1, 4), (0, 4, 2, 3), (0, 4, 3, 2), (0, 4, 4, 1), (0, 4, 5, 0), (0, 4, 5, 0), (0, 5, 0, 4), (0, 5, 0, 4), (0, 5, 1, 3), (0, 5, 1, 3), (0, 5, 2, 2), (0, 5, 3, 1), (0, 5, 4, 0), (0, 5, 4, 0), (0, 6, 0, 3), (0, 6, 0, 3), (0, 6, 1, 2), (0, 6, 1, 2), (0, 6, 2, 1), (0, 6, 2, 1), (0, 6, 3, 0), (0, 6, 3, 0), (0, 7, 0, 2), (0, 7, 0, 2), (0, 7, 1, 1), (0, 7, 1, 1), (0, 7, 2, 0), (0, 7, 2, 0), (1, 0, 4, 4), (1, 0, 4, 4), (1, 0, 5, 3), (1, 0, 5, 3), (1, 0, 6, 2), (1, 0, 6, 2), (1, 0, 7, 1), (1, 0, 7, 1), (1, 0, 7, 1), (1, 1, 3, 4), (1, 1, 3, 4), (1, 1, 4, 3), (1, 1, 5, 2), (1, 1, 5, 2), (1, 1, 6, 1), (1, 1, 6, 1), (1, 1, 7, 0), (1, 1, 7, 0), (1, 1, 7, 0), (1, 2, 2, 4), (1, 2, 3, 3), (1, 2, 4, 2), (1, 2, 5, 1), (1, 2, 6, 0), (1, 2, 6, 0), (1, 3, 1, 4), (1, 3, 1, 4), (1, 3, 2, 3), (1, 3, 3, 2), (1, 3, 4, 1), (1, 3, 5, 0), (1, 3, 5, 0), (1, 4, 0, 4), (1, 4, 0, 4), (1, 4, 1, 3), (1, 4, 2, 2), (1, 4, 3, 1), (1, 4, 4, 0), (1, 5, 0, 3), (1, 5, 0, 3), (1, 5, 1, 2), (1, 5, 2, 1), (1, 5, 3, 0), (1, 6, 0, 2), (1, 6, 0, 2), (1, 6, 1, 1), (1, 6, 1, 1), (1, 6, 2, 0), (1, 6, 2, 0), (1, 7, 0, 1), (1, 7, 0, 1), (1, 7, 1, 0), (1, 7, 1, 0), (2, 0, 3, 4), (2, 0, 3, 4), (2, 0, 4, 3), (2, 0, 4, 3), (2, 0, 5, 2), (2, 0, 5, 2), (2, 0, 6, 1), (2, 0, 6, 1), (2, 0, 7, 0), (2, 0, 7, 0), (2, 0, 7, 0), (2, 1, 2, 4), (2, 1, 3, 3), (2, 1, 4, 2), (2, 1, 5, 1), (2, 1, 6, 0), (2, 1, 6, 0), (2, 2, 1, 4), (2, 2, 1, 4), (2, 2, 2, 3), (2, 2, 3, 2), (2, 2, 4, 1), (2, 2, 5, 0), (2, 2, 5, 0), (2, 3, 0, 4), (2, 3, 0, 4), (2, 3, 1, 3), (2, 3, 2, 2), (2, 3, 3, 1), (2, 3, 4, 0), (2, 4, 0, 3), (2, 4, 0, 3), (2, 4, 1, 2), (2, 4, 2, 1), (2, 4, 3, 0), (2, 5, 0, 2), (2, 5, 0, 2), (2, 5, 1, 1), (2, 5, 2, 0), (2, 6, 0, 1), (2, 6, 0, 1), (2, 6, 1, 0), (2, 6, 1, 0), (2, 7, 0, 0), (2, 7, 0, 0), (3, 0, 2, 4), (3, 0, 2, 4), (3, 0, 3, 3), (3, 0, 4, 2), (3, 0, 5, 1), (3, 0, 5, 1), (3, 0, 6, 0), (3, 0, 6, 0), (3, 1, 1, 4), (3, 1, 1, 4), (3, 1, 2, 3), (3, 1, 3, 2), (3, 1, 4, 1), (3, 1, 5, 0), (3, 1, 5, 0), (3, 2, 0, 4), (3, 2, 0, 4), (3, 2, 1, 3), (3, 2, 2, 2), (3, 2, 3, 1), (3, 2, 4, 0), (3, 3, 0, 3), (3, 3, 0, 3), (3, 3, 1, 2), (3, 3, 2, 1), (3, 3, 3, 0), (3, 4, 0, 2), (3, 4, 1, 1), (3, 4, 2, 0), (3, 5, 0, 1), (3, 5, 0, 1), (3, 5, 1, 0), (3, 6, 0, 0), (3, 6, 0, 0), (4, 0, 1, 4), (4, 0, 1, 4), (4, 0, 2, 3), (4, 0, 3, 2), (4, 0, 4, 1), (4, 0, 5, 0), (4, 0, 5, 0), (4, 1, 0, 4), (4, 1, 0, 4), (4, 1, 1, 3), (4, 1, 2, 2), (4, 1, 3, 1), (4, 1, 4, 0), (4, 2, 0, 3), (4, 2, 0, 3), (4, 2, 1, 2), (4, 2, 2, 1), (4, 2, 3, 0), (4, 3, 0, 2), (4, 3, 1, 1), (4, 3, 2, 0), (4, 4, 0, 1), (4, 4, 1, 0), (4, 5, 0, 0), (4, 5, 0, 0), (5, 0, 0, 4), (5, 0, 0, 4), (5, 0, 1, 3), (5, 0, 1, 3), (5, 0, 2, 2), (5, 0, 3, 1), (5, 0, 4, 0), (5, 0, 4, 0), (5, 1, 0, 3), (5, 1, 0, 3), (5, 1, 1, 2), (5, 1, 2, 1), (5, 1, 3, 0), (5, 2, 0, 2), (5, 2, 0, 2), (5, 2, 1, 1), (5, 2, 2, 0), (5, 3, 0, 1), (5, 3, 0, 1), (5, 3, 1, 0), (5, 4, 0, 0), (5, 4, 0, 0), (6, 0, 0, 3), (6, 0, 0, 3), (6, 0, 1, 2), (6, 0, 1, 2), (6, 0, 2, 1), (6, 0, 2, 1), (6, 0, 3, 0), (6, 0, 3, 0), (6, 1, 0, 2), (6, 1, 0, 2), (6, 1, 1, 1), (6, 1, 2, 0), (6, 2, 0, 1), (6, 2, 0, 1), (6, 2, 1, 0), (6, 3, 0, 0), (6, 3, 0, 0)]
abbrev Wd1 := Fin 255
def dig1 (w : Wd1) : Fin 4 → ℕ := let t := WL1.getD w.val (0, 0, 0, 0); ![t.1, t.2.1, t.2.2.1, t.2.2.2]
/-- `l` and `r` have the same ancestor above level `j`. -/
def agree1 (j : ℕ) (l r : L16) : Prop := l.val / 2 ^ (4 - j) = r.val / 2 ^ (4 - j)
instance : Nonempty Wd1 := ⟨0⟩

section
attribute [local instance 10] Classical.propDecidable

/-- Coverage rule, as `covZ` with four levels. -/
def covZ1 {Z : Type} (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Wd1) (w : Wd1) : Prop :=
  (∀ j : Fin 4, (∃ i : M, agree1 j l (r i) ∧ (¬ agree1 (j + 1) l (r i) ∨ dig1 w j ≤ dig1 (v i) j)) ∨
      ∀ x : L16, agree1 j l x → ¬ agree1 (j + 1) l x → ∃ i, r i = x) ∧
    (M.Nonempty ∨ ∃ i, r i = l)
noncomputable def frZ1 {Z : Type} (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Wd1) : ℚ :=
  umean Wd1 fun w => if covZ1 M l r v w then 1 else 0
theorem frZ1_nonneg {Z : Type} (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Wd1) : 0 ≤ frZ1 M l r v :=
  umean_nonneg fun _ => by split_ifs <;> norm_num

/-- Coverage averaged over the signature words: one target, two targets of one owner. -/
noncomputable def pz {Z : Type} [DecidableEq Z] (M : Finset Z) (l : L16) (r : Z → L16) : ℚ := umean (M → Wd1) fun v => frZ1 M l r v
noncomputable def pz2 {Z : Type} [DecidableEq Z] (M : Finset Z) (l m : L16) (r : Z → L16) : ℚ := umean (M → Wd1) fun v => frZ1 M l r v * frZ1 M m r v

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
noncomputable def c1A (p : I → Own1 n) (t : Own1 n) : Finset I := univ.filter fun i => p i = t
/-- Same group. -/
noncomputable def c1G (p : I → Own1 n) (t : Own1 n) : Finset I := univ.filter fun i => (p i).1.val % 2 = t.1.val % 2 ∧ (p i).2 = t.2
/-- Same `x mod 4`. -/
noncomputable def c1L (p : I → Own1 n) (t : Own1 n) : Finset I := univ.filter fun i => (p i).2.val % 4 = t.2.val % 4
noncomputable def own1 (p : I → Own1 n) (t : Own1 n) : Finset (c1G p t) := univ.filter fun i => p i.val = t
noncomputable def frc1 (p : I → Own1 n) (t : Own1 n) (l : L16) (r : I → L16) (v : I → Wd1) : ℚ :=
  frZ1 (own1 p t) l (fun i => r i.val) fun i => v i.val.val

/-- Round 1 for two targets: mean over the signatures and the leaf of `t`, sum over the leaf of `t'`. -/
noncomputable def pairRound1 (Φ : (I → Owner) → Owner → Owner → ℚ) (p : I → Own1 n) (t t' : Own1 n) : ℚ :=
  umean (I → L16) fun r => umean (I → Wd1) fun v => umean L16 fun l => ∑ m : L16,
    frc1 p t l r v * frc1 p t' m r v * Φ (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m)
end

/-- State of a target: owner, rest of the group, rest of the class `x mod 4`. -/
noncomputable def s1A {I : Type} [Fintype I] {n : ℕ} (p : I → Own1 n) (t : Own1 n) : ℕ := (c1A p t).card
noncomputable def s1B {I : Type} [Fintype I] {n : ℕ} (p : I → Own1 n) (t : Own1 n) : ℕ := (c1G p t).card - (c1A p t).card
noncomputable def s1H {I : Type} [Fintype I] {n : ℕ} (p : I → Own1 n) (t : Own1 n) : ℕ := (c1L p t).card - (c1G p t).card

/-! ### Local tables. `hs univ {l} r` is the number of group signatures at leaf `l`; tables for two leaves are indexed by their xor. -/
def dx (l m : L16) : L16 := l ^^^ m
/-- The 14 xor values other than 0 and 8. -/
def E14 : Finset L16 := univ.filter fun e => e ≠ 0 ∧ e ≠ 8
abbrev Tb3 := ℕ → ℕ → ℕ → ℚ
abbrev Tb4 := ℕ → ℕ → ℕ → ℕ → ℚ

/-- One owner, two words, one leaf; weight `κ` at `l + 8`. -/
def K2OK (q : ℕ) (κ : ℚ) (K : Tb3) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) (x : ℕ),
  Fintype.card Z ≤ q → x ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x then pz2 M l l r * κ ^ hs univ {l + 8} r else 0) ≤
    K M.card (Fintype.card Z - M.card) x
/-- Two owners of one group, one leaf; weight `κ` at `l + 8`. -/
def J1OK (q : ℕ) (κ : ℚ) (J : Tb4) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M M' : Finset Z) (l : L16) (x : ℕ), Disjoint M M' →
  Fintype.card Z ≤ q → x ≤ Fintype.card Z →
    (umean (Z → L16) fun r => if hs univ {l} r = x then pz M l r * pz M' l r * κ ^ hs univ {l + 8} r else 0) ≤
      J M.card M'.card (Fintype.card Z - M.card - M'.card) x
/-- One owner, leaves `l` and `m` in different pairs `{l, l + 8}`; weight `κ` at `l + 8` and `m + 8`. -/
def TDOK (q : ℕ) (κ : ℚ) (T : L16 → Tb4) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : L16) (x z : ℕ), m ≠ l → m ≠ l + 8 →
  Fintype.card Z ≤ q → x + z ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x ∧ hs univ {m} r = z then
    pz2 M l m r * κ ^ (hs univ {l + 8} r + hs univ {m + 8} r) else 0) ≤ T (dx l m) M.card (Fintype.card Z - M.card) x z
/-- One owner, leaves `l` and `l + 8`; weight `e` at all other leaves. -/
def T8OK (q : ℕ) (e : ℚ) (T : Tb4) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) (x z : ℕ),
  Fintype.card Z ≤ q → x + z ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x ∧ hs univ {l + 8} r = z then
    pz2 M l (l + 8) r * e ^ (Fintype.card Z - x - z) else 0) ≤ T M.card (Fintype.card Z - M.card) x z
/-- Second moments with the same weights. -/
def SDOK (q : ℕ) (κ : ℚ) (S : L16 → Tb4) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : L16) (x z : ℕ), m ≠ l → m ≠ l + 8 →
  Fintype.card Z ≤ q → x + z ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x ∧ hs univ {m} r = z then
    pz M l r ^ 2 * κ ^ (hs univ {l + 8} r + hs univ {m + 8} r) else 0) ≤ S (dx l m) M.card (Fintype.card Z - M.card) x z
def S8OK (q : ℕ) (e : ℚ) (S : Tb4) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) (x z : ℕ),
  Fintype.card Z ≤ q → x + z ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x ∧ hs univ {l + 8} r = z then
    pz M l r ^ 2 * e ^ (Fintype.card Z - x - z) else 0) ≤ S M.card (Fintype.card Z - M.card) x z
/-- One target; weight `y` at `l + 8`, `z` at the other 14 leaves. -/
def KWOK (q : ℕ) (y z : ℚ) (K : Tb3) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) (x : ℕ),
  Fintype.card Z ≤ q → x ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x then
    pz M l r * (y ^ hs univ {l + 8} r * z ^ (Fintype.card Z - x - hs univ {l + 8} r)) else 0) ≤ K M.card (Fintype.card Z - M.card) x
/-- One target; weight `kh` at `l + 8` and `m + 8`, `kb` at `m`. -/
def KPOK (q : ℕ) (kh kb : ℚ) (K : L16 → Tb3) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : L16) (x : ℕ), m ≠ l → m ≠ l + 8 →
  Fintype.card Z ≤ q → x ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x then
    pz M l r * (kh ^ (hs univ {l + 8} r + hs univ {m + 8} r) * kb ^ hs univ {m} r) else 0) ≤ K (dx l m) M.card (Fintype.card Z - M.card) x

/-! ### Values -/
/-- At most a factor `κ` per step in the last coordinate. -/
structure HClo (q : ℕ) (κ : ℚ) (U : Tab) : Prop where
  k1 : 1 ≤ κ
  nn : ∀ a b h, a + b + h ≤ q → 0 ≤ U a b h
  clo : ∀ a b h, a + b + h + 1 ≤ q → U a b (h + 1) ≤ κ * U a b h

/-- Mean of `U x j k`: each of `H` signatures adds to `j` or to `k` (1/16 each), otherwise weight `γ`; each of `O` adds to `k` (1/8). -/
def b16 (γ : ℚ) (U : Tab) (x H O : ℕ) : ℚ := tri H (1 / 16) (1 / 16) γ fun j i => bin O (1 / 8) (7 / 8) fun k => U x j (i + k)
/-- Bound D0 at round 2 for two targets whose next states come from one group (`s` signatures; `x`, `z` hits). `u f ≥ f.u`, `f.v ≤ κ * u f`. -/
def d1V (K1 : ℕ → ℕ → ℕ → ℚ) (W X : Tab) (fs : List Fam) (u : Fam → ℚ) (s x z H O : ℕ) : ℚ :=
  b16 (14 / 16) W x H O * b16 (14 / 16) W z H O + b16 (14 / 16) X x H O * b16 (14 / 16) X z H O +
    (fs.map fun f => u f ^ (s - x - z) * tri H (1 / 16) (1 / 16) ((12 * u f + 2 * f.v) / 16) (fun j k => mrg K1 f x j z k) *
      ((12 * u f + 4 * f.v) / 16) ^ O).sum
/-- Bound M1 at round 2 for the leaves `l`, `l + 8` of one group. -/
def m81 (g : Fam) (x z H O : ℕ) : ℚ := g.E x z * ((14 * g.e0 + 2 * g.be) / 16) ^ H * ((14 * g.e0 + 2 * g.e1) / 16) ^ O
/-- The 15 other leaves of one group: `Td` for 14 of them, `T8` for `l + 8`. -/
def dmV (K1 : ℕ → ℕ → ℕ → ℚ) (W X : Tab) (fs : List Fam) (u : Fam → ℚ) (gs : List Fam) (Td : ℕ → ℕ → ℚ) (T8 : Fam → ℕ → ℕ → ℚ) (s H O : ℕ) : ℚ :=
  ∑ x ∈ range (s + 1), ∑ z ∈ range (s - x + 1), (Td x z * d1V K1 W X fs u s x z H O + (gs.map fun g => T8 g x z * m81 g x z H O).sum)
/-- `w` is at least the root of the product of two second moments. -/
def Rt (q : ℕ) (S : Tb4) (w : ℕ → Tb4) : Prop := ∀ a a' c x z, a + a' + c ≤ q → x + z ≤ a + a' + c →
  0 ≤ w a a' c x z ∧ S a (a' + c) x z * S a' (a + c) z x ≤ w a a' c x z ^ 2
/-- What round 2 gives for two targets with one round-1 group. -/
structure In2 {I : Type} [Fintype I] [DecidableEq I] (q : ℕ) (κ : ℚ) (K1 : ℕ → ℕ → ℕ → ℚ) (W X : Tab) (fs : List Fam) (u : Fam → ℚ) (gs : List Fam)
    (Φ : (I → Owner) → Owner → Owner → ℚ) : Prop where
  k0 : ∀ a b x, 0 ≤ K1 a b x
  hf : ∀ f ∈ fs, f.Ok q
  hg : ∀ g ∈ gs, g.Ok q
  hu : ∀ f ∈ fs, f.u ≤ u f ∧ f.v ≤ κ * u f
  yW : YOk q W
  yX : YOk q X
  cW : HClo q κ W
  cX : HClo q κ X
  d : D0OK q Φ (d0B K1 [W, X] fs)
  m : M1OK q Φ (m1B gs)

/-- Two groups: hits `x`, `z` at the two leaves. -/
def mg2 (K : Tb3) (E : ℕ → ℕ → ℚ) (a b a' b' : ℕ) : ℚ := ∑ x ∈ range (a + b + 1), ∑ z ∈ range (a' + b' + 1), K a b x * K a' b' z * E x z
/-- `P` absorbs the 14 other leaves (Cauchy-Schwarz). -/
def PrOK (q : ℕ) (γ : ℚ) (K : L16 → Tb3) (Y P : Tab) : Prop := ∀ a b h, a + b + h ≤ q → 0 ≤ P a b h ∧
  ∑ e ∈ E14, (∑ x ∈ range (a + b + 1), K e a b x * b16 γ Y x h (q - a - b - h)) ^ 2 ≤ P a b h ^ 2
/-- Relation H: same `x mod 4`, other group; `H` common signatures, `C` with another `x mod 4`. -/
def hV (K0 : Tb3) (E2 : ℕ → ℕ → ℚ) (e2 e1 : ℚ) (gs : List Fam) (KF : Fam → Tb3) (P : Tab) (a b a' b' H C : ℕ) : ℚ :=
  mg2 K0 E2 a b a' b' * ((14 + e2 + e1) / 16) ^ H * ((14 + 2 * e1) / 16) ^ C +
  (gs.map fun g => mg2 (KF g) g.E a b a' b' * ((14 * g.e0 + 2 * g.be) / 16) ^ H * ((14 * g.e0 + 2 * g.e1) / 16) ^ C).sum + P a b H * P a' b' H
/-- Relation D: other `x mod 4`. The factor 2 counts the leaves `l` and `l + 8`. -/
def dV (gs : List Fam) (KF : Fam → Tb3) (P : Tab) (a b h a' b' h' C : ℕ) : ℚ :=
  2 * (gs.map fun g => mg2 (KF g) g.E a b a' b' * ((14 * g.e0 + g.be + g.e1) / 16) ^ (h + h') * ((14 * g.e0 + 2 * g.e1) / 16) ^ C).sum +
    P a b h * P a' b' h'
end P512S
