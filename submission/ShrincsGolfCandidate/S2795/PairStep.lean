import ShrincsGolfCandidate.S2795.PairModel

/-!
# One middle round for both moments, and the induction over the rounds (`Step.lean`)

The integer score only chooses the class (light or heavy), so the moment `E[f ^ m; score]` of a path is a linear recursion
in the state. Scores at or above `J` share slot `J`. A round with owner load 8 or more counts as covered, with score 0.
-/

namespace P512S

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm funProdEquiv)
open Finset

section
attribute [local instance 10] Classical.propDecidable

/-- Leaves and words of one signature in `k` middle rounds. -/
abbrev Tape : ℕ → Type
  | 0 => Unit
  | k + 1 => (Leaf × Wd) × Tape k
/-- Target leaves of `k` middle rounds. -/
abbrev Pth : ℕ → Type
  | 0 => Unit
  | k + 1 => Leaf × Pth k
noncomputable instance instTape : ∀ k, Fintype (Tape k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd _ _ inferInstance (instTape k)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Product of the covered fractions of `k` middle rounds. -/
noncomputable def pre : (k : ℕ) → (I → Owner) → Owner → Pth k → (I → Tape k) → ℚ
  | 0, _, _, _, _ => 1
  | k + 1, p, t, l, h => frc p t l.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
      pre k (fun i => shift (p i) (h i).1.1) (shift t l.1) l.2 fun i => (h i).2

theorem pre_nonneg : ∀ (k : ℕ) (p : I → Owner) (t : Owner) (l : Pth k) (h : I → Tape k), 0 ≤ pre k p t l h
  | 0, _, _, _, _ => zero_le_one
  | k + 1, _, _, _, _ => mul_nonneg (frZ_nonneg _ _ _ _) (pre_nonneg k _ _ _ _)

/-- Owner load after `k` middle rounds. -/
noncomputable def load : (k : ℕ) → (I → Owner) → Owner → Pth k → (I → Tape k) → ℕ
  | 0, p, t, _, _ => (clA p t).card
  | k + 1, p, t, l, h => load k (fun i => shift (p i) (h i).1.1) (shift t l.1) l.2 fun i => (h i).2

/-- Score of one round. -/
noncomputable def sc8 (sc : ℚ → ℕ) (a : ℕ) (f : ℚ) : ℕ := if 8 ≤ a then 0 else sc f

/-- Score of `k` middle rounds and of the last round (`ls`, by its owner load). -/
noncomputable def scr (sc : ℚ → ℕ) (ls : ℕ → ℕ) : (k : ℕ) → (I → Owner) → Owner → Pth k → (I → Tape k) → ℕ
  | 0, p, t, _, _ => ls (clA p t).card
  | k + 1, p, t, l, h => sc8 sc (clA p t).card (frc p t l.1 (fun i => (h i).1.1) fun i => (h i).1.2) +
      scr sc ls k (fun i => shift (p i) (h i).1.1) (shift t l.1) l.2 fun i => (h i).2

/-- Moment `m` of the path's coverage over the signatures whose score satisfies `P`. `L a` is the last round's moment at
    owner load `a`. -/
noncomputable def mom (sc : ℚ → ℕ) (ls : ℕ → ℕ) (L : ℕ → ℚ) (m k : ℕ) (p : I → Owner) (t : Owner) (l : Pth k)
    (P : ℕ → Prop) : ℚ :=
  umean (I → Tape k) fun h => if P (scr sc ls k p t l h) then pre k p t l h ^ m * L (load k p t l h) else 0

variable {sc : ℚ → ℕ} {ls : ℕ → ℕ} {L : ℕ → ℚ} {m : ℕ}

theorem umean_tape {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : (I → A) → (I → B) → (I → C) → ℚ) :
    umean (I → (A × B) × C) (fun h => f (fun i => (h i).1.1) (fun i => (h i).1.2) fun i => (h i).2) =
      umean (I → A) fun a => umean (I → B) fun b => umean (I → C) fun c => f a b c := by
  rw [← umean_equiv (funProdEquiv I (A × B) C).symm, umean_prod, ← umean_equiv (funProdEquiv I A B).symm, umean_prod]
  rfl

theorem mom_succ (k : ℕ) (p : I → Owner) (t : Owner) (l : Pth (k + 1)) (P : ℕ → Prop) :
    mom sc ls L m (k + 1) p t l P = umean (I → Leaf) fun r => umean (I → Wd) fun v =>
      frc p t l.1 r v ^ m * mom sc ls L m k (fun i => shift (p i) (r i)) (shift t l.1) l.2
        fun n => P (sc8 sc (clA p t).card (frc p t l.1 r v) + n) := by
  have h := umean_tape (I := I) (A := Leaf) (B := Wd) (C := Tape k) fun r v c =>
    if P (sc8 sc (clA p t).card (frc p t l.1 r v) + scr sc ls k (fun i => shift (p i) (r i)) (shift t l.1) l.2 c) then
      (frc p t l.1 r v * pre k (fun i => shift (p i) (r i)) (shift t l.1) l.2 c) ^ m *
        L (load k (fun i => shift (p i) (r i)) (shift t l.1) l.2 c) else 0
  refine Eq.trans h ?_
  refine umean_congr fun r => umean_congr fun v => ?_
  unfold mom
  rw [← umean_mul_left]
  refine umean_congr fun c => ?_
  split_ifs
  · rw [mul_pow, mul_assoc]
  · rw [mul_zero]

/-- **Local law** of one round: mean of `f ^ m` over `x` hits at the target leaf and score `e`, for a group `Z` of
    signatures with owner class `M`. -/
noncomputable def wgt (sc : ℚ → ℕ) (m : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf) (x e : ℕ) : ℚ :=
  umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
    if (univ.filter fun i => r i = l).card = x ∧ sc (frZ M l r v) = e then frZ M l r v ^ m else 0

/-- `w s a x e` bounds the local law, scaled by `2 ^ (3 s + 24)`, for owner loads `a < 8`. -/
def LawOK (sc : ℚ → ℕ) (m q : ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ s a x e, s ≤ q → a ≤ s → a < 8 → x ≤ s → ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf),
    Fintype.card Z = s → M.card = a → wgt sc m M l x e * 2 ^ (3 * s + 24) ≤ w s a x e

/-- Row 8 is the binomial law with score 0. -/
def Row8 (q : ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s x, s ≤ q → 8 ≤ s → x ≤ s → bw s x * 2 ^ 24 ≤ w s 8 x 0

/-- Division by `2 ^ k`, rounded up. -/
def cdv (a k : ℕ) : ℕ := (a + (2 ^ k - 1)) / 2 ^ k

theorem le_cdv (a k : ℕ) : (a : ℚ) / 2 ^ k ≤ cdv a k := by
  have h2 : 0 < 2 ^ k := by positivity
  have h : a ≤ cdv a k * 2 ^ k := by
    unfold cdv
    have := Nat.lt_div_mul_add (a := a + (2 ^ k - 1)) h2
    omega
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast h

/-- Value after the round, at score class `i`, from score `e` and hits `x`, `j`, `k`. -/
def phi (J n : ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) (i e x j k : ℕ) : ℕ :=
  ∑ i' ∈ range n, if min (i' + e) J = i then U (min x 8) (x + j - min x 8) k i' else 0

/-- **The linear recursion** (before rounding) at state `(c, b, h)`, load `q`, with `o = q - (c + b) - h`. -/
def stp (J n D q : ℕ) (w U : ℕ → ℕ → ℕ → ℕ → ℕ) (c b h i : ℕ) : ℕ :=
  ∑ x ∈ range (c + b + 1), ∑ e ∈ range (D + 1), w (c + b) c x e *
    ∑ j ∈ range (h + 1), ∑ k ∈ range (q - (c + b) - h + 1), bw h j * bw (q - (c + b) - h) k * phi J n U i e x j k

/-- `U` bounds the moment `m` of `k` middle rounds in every state and score class below `n`, at scale `2 ^ E`. -/
def Bd (I : Type) [Fintype I] [DecidableEq I] (sc : ℚ → ℕ) (ls : ℕ → ℕ) (L : ℕ → ℚ) (m J n E k : ℕ)
    (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : I → Owner) (t : Owner) (l : Pth k), ∀ i < n, mom sc ls L m k p t l (fun z => min z J = i) * 2 ^ E ≤
    U (min (clA p t).card 8) ((clG p t).card - min (clA p t).card 8) ((clL p t).card - (clG p t).card) i

theorem frZ_pow_le_one {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : frZ M l r v ^ m ≤ 1 :=
  pow_le_one₀ (frZ_nonneg M l r v) (frZ_le_one M l r v)

/-- The local law with owner load 8 or more counted as covered. -/
theorem law8 {q : ℕ} {w : ℕ → ℕ → ℕ → ℕ → ℕ} (hw : LawOK sc m q w) (h8 : Row8 q w) {Z : Type} [Fintype Z]
    [DecidableEq Z] (M : Finset Z) (l : Leaf) {s x : ℕ} (e : ℕ) (hs : Fintype.card Z = s) (hq : s ≤ q) (hx : x ≤ s) :
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
      if (univ.filter fun i => r i = l).card = x ∧ sc8 sc M.card (frZ M l r v) = e then
        (if 8 ≤ M.card then 1 else frZ M l r v ^ m) else 0) * 2 ^ (3 * s + 24) ≤ w s (min M.card 8) x e := by
  have hM : M.card ≤ s := hs ▸ card_le_univ M
  by_cases ha : 8 ≤ M.card
  · simp only [sc8, ha, if_true, min_eq_right ha, umean_const]
    by_cases he : e = 0
    · subst he
      simp only [and_true]
      have h := hits (α := Z) l fun n => if n = x then (1 : ℚ) else 0
      rw [hs] at h
      rw [h]
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq' (range (s + 1)) x, if_pos (mem_range.mpr (by omega))]
      have h1 : ((bw s x * 2 ^ 24 : ℕ) : ℚ) ≤ w s 8 x 0 := by exact_mod_cast h8 s x hq (by omega) hx
      refine le_trans (le_of_eq ?_) h1
      have h2 : (2 : ℚ) ^ (3 * s + 24) = 8 ^ s * 2 ^ 24 := by rw [pow_add, pow_mul]; norm_num
      rw [h2]; unfold bw; push_cast; field_simp; norm_num
    · have : ∀ r : Z → Leaf, (if (univ.filter fun i => r i = l).card = x ∧ 0 = e then (1 : ℚ) else 0) = 0 := fun r =>
        if_neg fun h => he h.2.symm
      simp_rw [this]
      rw [umean_const, zero_mul]; positivity
  · have hlt : M.card < 8 := by omega
    simp only [sc8, ha, if_false, min_eq_left hlt.le]
    exact hw s M.card x e hq hM hlt hx M l hs rfl

/-- Mean of `g * Ψ (e, x)` from the joint law of `e` and `x`. -/
theorem mix {Ω : Type} [Fintype Ω] {g : Ω → ℚ} {X Y : Ω → ℕ} {s D : ℕ} (hX : ∀ ω, X ω ≤ s) {W Ψ : ℕ → ℕ → ℚ}
    (hΨ : ∀ x e, 0 ≤ Ψ x e) (hW : ∀ x ≤ s, ∀ e, umean Ω (fun ω => if X ω = x ∧ Y ω = e then g ω else 0) ≤ W x e)
    (hD : ∀ x ≤ s, ∀ e, D < e → W x e = 0) :
    umean Ω (fun ω => g ω * Ψ (X ω) (Y ω)) ≤ ∑ x ∈ range (s + 1), ∑ e ∈ range (D + 1), W x e * Ψ x e := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ ω, Y ω ≤ N := ⟨∑ ω, Y ω, fun ω => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ ω)⟩
  have h1 : ∀ ω, g ω * Ψ (X ω) (Y ω) = ∑ x ∈ range (s + 1), ∑ e ∈ range (D + N + 1),
      (if X ω = x ∧ Y ω = e then g ω else 0) * Ψ x e := fun ω => by
    rw [sum_eq_single (X ω), sum_eq_single (Y ω)]
    · simp
    · intro e _ he; rw [if_neg fun h => he h.2.symm, zero_mul]
    · intro h; exact absurd (mem_range.mpr (by have := hN ω; omega)) h
    · intro x _ hx; exact sum_eq_zero fun e _ => by rw [if_neg fun h => hx h.1.symm, zero_mul]
    · intro h; exact absurd (mem_range.mpr (by have := hX ω; omega)) h
  simp_rw [h1, umean_sum, umean_mul_right]
  refine sum_le_sum fun x hx => ?_
  refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
    (hW x (Nat.lt_succ_iff.mp (mem_range.mp hx)) e) (hΨ x e)).trans (le_of_eq ?_)
  symm
  refine sum_subset (range_subset_range.mpr (by omega)) fun e _ he => ?_
  rw [hD x (Nat.lt_succ_iff.mp (mem_range.mp hx)) e (by rw [mem_range] at he; omega), zero_mul]

/-- **One middle round**: the recursion bounds the moment of the next state, for each score class. -/
theorem step_ok {J n D E q k : ℕ} {w U : ℕ → ℕ → ℕ → ℕ → ℕ} (hI : Fintype.card I = q) (_hn : n = J ∨ n = J + 1)
    (hL : ∀ a, 0 ≤ L a) (hw : LawOK sc m q w) (h8 : Row8 q w)
    (hD : ∀ s c x e, s ≤ q → c ≤ s → c ≤ 8 → x ≤ s → D < e → w s c x e = 0)
    (hU : Bd I sc ls L m J n E k U) :
    Bd I sc ls L m J n E (k + 1) fun c b h i => cdv (stp J n D q w U c b h i) (3 * q + 24) := by
  intro p t l i hi
  set a := (clA p t).card with ha
  set s := (clG p t).card with hs
  set u := (clL p t).card with hu
  have has : a ≤ s := card_le_card (clA_sub p t)
  have hsu : s ≤ u := card_le_card (clG_sub p t)
  have huq : u ≤ q := hI ▸ card_le_univ _
  refine le_trans ?_ (le_cdv _ _)
  rw [mom_succ, ← umean_mul_right]
  -- bound by the next state
  have key : ∀ (r : I → Leaf) (v : I → Wd),
      frc p t l.1 r v ^ m * mom sc ls L m k (fun i => shift (p i) (r i)) (shift t l.1) l.2
        (fun z => min (sc8 sc a (frc p t l.1 r v) + z) J = i) * 2 ^ E ≤
      (if 8 ≤ (ownM p t).card then 1 else frZ (ownM p t) l.1 (fun i => r i.val) (fun i => v i.val.val) ^ m) *
        (phi J n U i (sc8 sc (ownM p t).card (frZ (ownM p t) l.1 (fun i => r i.val) fun i => v i.val.val))
          (univ.filter fun i : clG p t => r i.val = l.1).card
          ((clL p t).filter fun i => i ∉ clG p t ∧ r i = l.1).card (univ.filter fun i => i ∉ clL p t ∧ r i = l.1).card : ℕ) := by
    intro r v
    rw [card_ownM, ← ha]
    change frc p t l.1 r v ^ m * _ * _ ≤ (if 8 ≤ a then 1 else frc p t l.1 r v ^ m) * _
    change _ ≤ _ * ((phi J n U i (sc8 sc a (frc p t l.1 r v)) _ _ _ : ℕ) : ℚ)
    generalize sc8 sc a (frc p t l.1 r v) = e
    have hf0 : 0 ≤ frc p t l.1 r v := frZ_nonneg _ _ _ _
    have hf1 : frc p t l.1 r v ^ m ≤ 1 := frZ_pow_le_one _ _ _ _
    obtain ⟨n1, n2, n3⟩ := next_state p t l.1 r
    rw [mul_assoc]
    refine mul_le_mul (by split_ifs; exacts [hf1, le_rfl]) ?_ ?_ (by split_ifs; exacts [zero_le_one, pow_nonneg hf0 m])
    · -- split of the score class
      have hs1 : mom sc ls L m k (fun i => shift (p i) (r i)) (shift t l.1) l.2 (fun z => min (e + z) J = i) ≤
          ∑ i' ∈ range n, if min (i' + e) J = i then
            mom sc ls L m k (fun i => shift (p i) (r i)) (shift t l.1) l.2 (fun z => min z J = i') else 0 := by
        have : ∀ i', (if min (i' + e) J = i then
            mom sc ls L m k (fun i => shift (p i) (r i)) (shift t l.1) l.2 (fun z => min z J = i') else 0) =
            umean (I → Tape k) fun h => if min (i' + e) J = i ∧ min (scr sc ls k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h) J = i' then
              pre k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h ^ m *
                L (load k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h) else 0 := fun i' => by
          by_cases hc : min (i' + e) J = i
          · simp only [hc, if_true, true_and]; exact umean_congr fun h => by congr
          · simp only [hc, if_false, false_and]; simp [umean]
        simp_rw [this]
        rw [← umean_sum]
        refine umean_mono fun h => ?_
        generalize scr sc ls k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h = z
        have hT : 0 ≤ pre k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h ^ m *
                L (load k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h) := by
          exact mul_nonneg (pow_nonneg (pre_nonneg _ _ _ _ _) m) (hL _)
        generalize pre k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h ^ m *
                L (load k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h) = T at hT
        by_cases hc : min (e + z) J = i
        · rw [if_pos hc]
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i' => if min (i' + e) J = i ∧ min z J = i' then T else 0)
            (fun i' _ => by split_ifs; exacts [hT, le_rfl]) (mem_range.mpr (show min z J < n by omega)))
          exact (if_pos ⟨by omega, rfl⟩).symm
        · rw [if_neg hc]; exact sum_nonneg fun i' _ => by split_ifs; exacts [hT, le_rfl]
      refine (mul_le_mul_of_nonneg_right hs1 (by positivity)).trans ?_
      unfold phi
      push_cast
      rw [sum_mul]
      refine sum_le_sum fun i' hi' => ?_
      split_ifs
      · have h := hU (fun i => shift (p i) (r i)) (shift t l.1) l.2 i' (mem_range.mp hi')
        rw [n1, n2, n3, Nat.add_sub_cancel_left] at h
        exact h
      · rw [zero_mul]
    · refine mul_nonneg (umean_nonneg fun h => ?_) (by positivity)
      split_ifs
      · exact mul_nonneg (pow_nonneg (pre_nonneg _ _ _ _ _) m) (hL _)
      · exact le_rfl
  simp_rw [← umean_mul_right]
  refine (umean_mono fun r => umean_mono fun v => key r v).trans ?_
  rw [round_law p t l.1 (h := u - s) (o := q - u) rfl (by rw [hI]) fun r v j k =>
    (if 8 ≤ (ownM p t).card then 1 else frZ (ownM p t) l.1 r v ^ m) *
      (phi J n U i (sc8 sc (ownM p t).card (frZ (ownM p t) l.1 r v)) (univ.filter fun i => r i = l.1).card j k : ℕ)]
  let Ψ : ℕ → ℕ → ℚ := fun x e => ∑ j ∈ range (u - s + 1), ∑ k ∈ range (q - u + 1),
    (bw (u - s) j : ℚ) / 8 ^ (u - s) * ((bw (q - u) k : ℚ) / 8 ^ (q - u)) * (phi J n U i e x j k : ℕ)
  have hmix := mix (Ω := (clG p t → Leaf) × (ownM p t → Wd))
    (g := fun ω => if 8 ≤ (ownM p t).card then 1 else frZ (ownM p t) l.1 ω.1 ω.2 ^ m)
    (X := fun ω => (univ.filter fun i => ω.1 i = l.1).card)
    (Y := fun ω => sc8 sc (ownM p t).card (frZ (ownM p t) l.1 ω.1 ω.2)) (s := s) (D := D)
    (fun ω => (card_le_univ _).trans_eq (Fintype.card_coe _)) (W := fun x e => (w s (min a 8) x e : ℚ) / 2 ^ (3 * s + 24))
    (Ψ := Ψ) (fun x e => sum_nonneg fun j _ => sum_nonneg fun k _ => by positivity)
    (fun x hx e => by
      rw [le_div_iff₀ (by positivity), umean_prod]
      have := law8 hw h8 (ownM p t) l.1 e (Fintype.card_coe _) (hsu.trans huq) hx
      rwa [card_ownM] at this ⊢)
    (fun x hx e he => by simp [hD s _ x e (hsu.trans huq) ((min_le_left a 8).trans has) (min_le_right a 8) hx he])
  rw [umean_prod] at hmix
  refine le_trans (le_of_eq ?_) (hmix.trans (le_of_eq ?_))
  · refine umean_congr fun r => umean_congr fun v => ?_
    simp only [Ψ, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  · have e1 : min a 8 + (s - min a 8) = s := by omega
    have e2 : q - s - (u - s) = q - u := by omega
    unfold stp
    rw [e1, e2]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun e _ => ?_
    simp only [Ψ, mul_sum, sum_div]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    have e3 : (2 : ℚ) ^ (3 * q + 24) = 2 ^ (3 * s + 24) * 8 ^ (u - s) * 8 ^ (q - u) := by
      rw [show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    rw [e3]; field_simp

/-- **No middle round left**: only the last round, by owner load. -/
theorem base_ok {J n E : ℕ} {T : ℕ → ℕ → ℕ} (hT : ∀ a ≤ Fintype.card I, min (ls a) J < n → L a * 2 ^ E ≤ T (min a 8) (min (ls a) J)) :
    Bd I sc ls L m J n E 0 fun c _ _ i => T c i := by
  intro p t l i hi
  have h : mom sc ls L m 0 p t l (fun z => min z J = i) = if min (ls (clA p t).card) J = i then L (clA p t).card else 0 := by
    unfold mom scr pre load
    rw [umean_const, one_pow, one_mul]
  rw [h]
  split_ifs with hc
  · subst hc; exact hT _ (card_le_univ _) hi
  · rw [zero_mul]; positivity

/-- Table after `k` middle rounds. -/
def itU (J n D q : ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℕ) (T : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0 => fun c _ _ i => T c i
  | k + 1 => fun c b h i => cdv (stp J n D q w (itU J n D q w T k) c b h i) (3 * q + 24)

/-- **Induction over the middle rounds.** -/
theorem rounds_ok {J n D E q : ℕ} {w : ℕ → ℕ → ℕ → ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hI : Fintype.card I = q)
    (hn : n = J ∨ n = J + 1) (hL : ∀ a, 0 ≤ L a) (hw : LawOK sc m q w) (h8 : Row8 q w)
    (hD : ∀ s c x e, s ≤ q → c ≤ s → c ≤ 8 → x ≤ s → D < e → w s c x e = 0)
    (hT : ∀ a ≤ q, min (ls a) J < n → L a * 2 ^ E ≤ T (min a 8) (min (ls a) J)) :
    ∀ k, Bd I sc ls L m J n E k (itU J n D q w T k)
  | 0 => base_ok (hI ▸ hT)
  | k + 1 => step_ok hI hn hL hw h8 hD (rounds_ok hI hn hL hw h8 hD hT k)

end
end P512S
