import ShrincsGolfCandidate.S2795.PairR0Def
/-! Round 0: coverage of the targets for a fixed group of signatures, local laws with random owners inside the group. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset funProdEquiv)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g : ℕ}

theorem frZ0_nonneg {Z : Type} (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Wd0) : 0 ≤ frZ0 M l r v :=
  umean_nonneg fun _ => by split_ifs <;> norm_num
theorem pz0_nonneg {Z : Type} [DecidableEq Z] (M : Finset Z) (l : L16) (r : Z → L16) : 0 ≤ pz0 M l r := umean_nonneg fun _ => frZ0_nonneg _ _ _ _
theorem pz02_nonneg {Z : Type} [DecidableEq Z] (M : Finset Z) (l m : L16) (r : Z → L16) : 0 ≤ pz02 M l m r :=
  umean_nonneg fun _ => mul_nonneg (frZ0_nonneg _ _ _ _) (frZ0_nonneg _ _ _ _)

/-- **Tool T4.** More own signatures cover more. -/
theorem frZ0_mono {Z : Type} {M M' : Finset Z} (h : M ⊆ M') (l : L16) (r : Z → L16) (v : Z → Wd0) :
    frZ0 M l r (fun i => v i.val) ≤ frZ0 M' l r fun i => v i.val := by
  refine umean_mono fun w => ?_
  have : covZ0 M l r (fun i => v i.val) w → covZ0 M' l r (fun i => v i.val) w := fun ⟨c, d⟩ =>
    ⟨fun j => (c j).imp (fun ⟨i, hi⟩ => ⟨⟨i.val, h i.2⟩, hi⟩) id, d.imp (fun ⟨i, hi⟩ => ⟨i, h hi⟩) id⟩
  by_cases c : covZ0 M l r (fun i => v i.val) w
  · rw [if_pos c, if_pos (this c)]
  · rw [if_neg c]; split_ifs <;> norm_num

variable {Z : Type} [Fintype Z] [DecidableEq Z]
theorem pz0_up (M : Finset Z) (l : L16) (r : Z → L16) : pz0 M l r = umean (Z → Wd0) fun v => frZ0 M l r fun i => v i.val := (umean_restrict_finset M _).symm
theorem pz02_up (M : Finset Z) (l m : L16) (r : Z → L16) : pz02 M l m r = umean (Z → Wd0) fun v => frZ0 M l r (fun i => v i.val) * frZ0 M m r fun i => v i.val :=
  (umean_restrict_finset M fun v => frZ0 M l r v * frZ0 M m r v).symm
/-- Words of different owners are independent. -/
theorem pz0_mul {M M' : Finset Z} (d : Disjoint M M') (l m : L16) (r : Z → L16) :
    umean (Z → Wd0) (fun v => frZ0 M l r (fun i => v i.val) * frZ0 M' m r fun i => v i.val) = pz0 M l r * pz0 M' m r := by
  rw [pz0_up, pz0_up]
  have D : ∀ (M : Finset Z) l, Dep M fun v : Z → Wd0 => frZ0 M l r fun i => v i.val := fun M l v v' h => by
    show frZ0 M l r _ = frZ0 M l r _
    congr 1; exact funext fun i => h i.val i.2
  exact indep (D M l) (D M' m) d
theorem pz02_all (M : Finset Z) (l m : L16) (r : Z → L16) : pz02 M l m r ≤ pz02 univ l m r := by
  rw [pz02_up, pz02_up]
  exact umean_mono fun v => mul_le_mul (frZ0_mono (subset_univ _) l r v) (frZ0_mono (subset_univ _) m r v) (frZ0_nonneg _ _ _ _) (frZ0_nonneg _ _ _ _)
theorem pz0_all {M M' : Finset Z} (d : Disjoint M M') (l m : L16) (r : Z → L16) : pz0 M l r * pz0 M' m r ≤ pz02 univ l m r := by
  rw [← pz0_mul d, pz02_up]
  exact umean_mono fun v => mul_le_mul (frZ0_mono (subset_univ _) l r v) (frZ0_mono (subset_univ _) m r v) (frZ0_nonneg _ _ _ _) (frZ0_nonneg _ _ _ _)

/-! ### Random owners inside the group -/
def ow (a : Fin g) (e : Z → Fin g) : Finset Z := univ.filter fun i => e i = a
theorem ow_dis {a b : Fin g} (h : a ≠ b) (e : Z → Fin g) : Disjoint (ow a e) (ow b e) := by
  rw [disjoint_left]; intro i h1 h2; exact h ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

theorem mean_g (a : Fin g) (F : ℕ → ℚ) : umean (Z → Fin g) (fun e => F (ow a e).card) = bin (Fintype.card Z) (1 / g) ((g - 1) / g) F := by
  have : Nonempty (Fin g) := ⟨a⟩
  have e : ∀ T : Finset Z, ∀ F : ℕ → ℚ, umean (Z → Fin g) (fun e => F (hs T {a} e)) = bin T.card (1 / g) ((g - 1) / g) F := fun T => by
    induction T using Finset.induction_on with
    | empty => intro F; simp [hs, bin, umean_const]
    | insert i T hi ih =>
      intro F
      rw [mean_upd i, card_insert_of_notMem hi, bin_succ, ← ih, ← ih]
      simp only [hs_insert hi]
      unfold umean
      rw [← sum_add_sum_compl {a}, sum_congr (s₁ := {a}) rfl fun a ha => by rw [if_pos ha],
        sum_congr (s₁ := {a}ᶜ) rfl fun a ha => by rw [if_neg (mem_compl.mp ha)]]
      have g1 : 1 ≤ g := a.pos
      simp only [sum_const, nsmul_eq_mul, add_zero, card_compl, card_singleton, Fintype.card_fin]; push_cast [g1]; ring
  have := e univ F
  rw [card_univ] at this
  rw [← this]; simp [hs, ow]
theorem mean_gg {a b : Fin g} (h : a ≠ b) (F : ℕ → ℕ → ℚ) : umean (Z → Fin g) (fun e => F (ow a e).card (ow b e).card) =
    tri (Fintype.card Z) (1 / g) (1 / g) ((g - 2) / g) F := by
  have : Nonempty (Fin g) := ⟨a⟩
  have t := mean_tri (I := Z) (P := {a}) (Q := {b}) (by simpa using h) (fun _ : Fin g => (1 : ℚ)) univ F
  have c : (({a} ∪ {b} : Finset (Fin g))ᶜ.card : ℚ) = g - 2 := by
    have : ({a} ∪ {b} : Finset (Fin g)).card = 2 := card_pair h
    have l := card_le_univ ({a} ∪ {b} : Finset (Fin g))
    rw [this, Fintype.card_fin] at l
    rw [card_compl, this, Fintype.card_fin]; push_cast [l]; ring
  simp only [prod_const_one, one_mul, sum_const, nsmul_eq_mul, mul_one, card_singleton, Nat.cast_one, c, Fintype.card_fin, card_univ] at t
  rw [← t]; simp [hs, ow]

/-- Coverage with random owners: one target; one owner twice at one leaf; two owners. -/
noncomputable def q1 (a : Fin g) (l : L16) (r : Z → L16) : ℚ := umean (Z → Fin g) fun e => pz0 (ow a e) l r
noncomputable def q2 (a b : Fin g) (l m : L16) (r : Z → L16) : ℚ := umean (Z → Fin g) fun e => if a = b then pz02 (ow a e) l m r else pz0 (ow a e) l r * pz0 (ow b e) m r
theorem q1_nonneg (a : Fin g) (l : L16) (r : Z → L16) : 0 ≤ q1 a l r := umean_nonneg fun _ => pz0_nonneg _ _ _
theorem q2_nonneg (a b : Fin g) (l m : L16) (r : Z → L16) : 0 ≤ q2 a b l m r := umean_nonneg fun _ => by
  split_ifs
  · exact pz02_nonneg _ _ _ _
  · exact mul_nonneg (pz0_nonneg _ _ _) (pz0_nonneg _ _ _)
theorem q2_all (a b : Fin g) (l m : L16) (r : Z → L16) : q2 a b l m r ≤ pz02 univ l m r := by
  have : Nonempty (Fin g) := ⟨a⟩
  refine (umean_mono fun e => ?_).trans_eq (umean_const (Z → Fin g) _)
  split_ifs with h
  · exact pz02_all _ _ _ _
  · exact pz0_all (ow_dis h e) _ _ _

theorem pullE {S : Type} [Fintype S] (P : S → Prop) [DecidablePred P] {E : Type} [Fintype E] (f : E → S → ℚ) (w : S → ℚ) :
    umean S (fun r => if P r then umean E (fun e => f e r) * w r else 0) = umean E fun e => umean S fun r => if P r then f e r * w r else 0 := by
  rw [umean_comm]
  refine umean_congr fun r => ?_
  split_ifs
  · rw [umean_mul_right]
  · unfold umean; simp

theorem law1 {q : ℕ} {w : L16 → ℚ} {K : Tb3} (h : T1OK q w K) (a : Fin g) (l : L16) {x : ℕ} (hq : Fintype.card Z ≤ q) (hx : x ≤ Fintype.card Z) :
    umean (Z → L16) (fun r => if hs univ {l} r = x then q1 a l r * ∏ i, w (dx l (r i)) else 0) ≤ Lg g K (Fintype.card Z) x := by
  unfold q1 Lg
  rw [pullE, ← mean_g a fun m => K m (Fintype.card Z - m) x]
  exact umean_mono fun e => h Z (ow a e) l x hq hx
theorem law2 {q : ℕ} {w : L16 → ℚ} {K : Tb3} (h : T2OK q w K) (a : Fin g) (l : L16) {x : ℕ} (hq : Fintype.card Z ≤ q) (hx : x ≤ Fintype.card Z) :
    umean (Z → L16) (fun r => if hs univ {l} r = x then q2 a a l l r * ∏ i, w (dx l (r i)) else 0) ≤ Lg g K (Fintype.card Z) x := by
  unfold q2 Lg
  simp only [if_true]
  rw [pullE, ← mean_g a fun m => K m (Fintype.card Z - m) x]
  exact umean_mono fun e => h Z (ow a e) l x hq hx
theorem lawJ {q : ℕ} {w : L16 → ℚ} {J : Tb4} (h : TGOK q w J) {a b : Fin g} (ab : a ≠ b) (l : L16) {x : ℕ} (hq : Fintype.card Z ≤ q) (hx : x ≤ Fintype.card Z) :
    umean (Z → L16) (fun r => if hs univ {l} r = x then q2 a b l l r * ∏ i, w (dx l (r i)) else 0) ≤ Lj g J (Fintype.card Z) x := by
  unfold q2 Lj
  simp only [if_neg ab]
  rw [pullE, ← mean_gg ab fun m m' => J m m' (Fintype.card Z - m - m') x]
  exact umean_mono fun e => h Z (ow a e) (ow b e) l x (ow_dis ab e) hq hx

/-! ### From the round to one group -/
/-- Signatures in group `u`, by their cell (group, leaf). -/
def Wc (u : Fin n) : Finset (Own1 n) := univ.filter fun c => c.1 = u
/-- Coverage of both targets, mean over the owners inside the groups and over the words. -/
noncomputable def cv2 (P : I → Own1 n) (t t' : Own0 n g) (l m : L16) : ℚ := umean (I → Fin g) fun e => umean (I → Wd0) fun v =>
  frc0 (fun i => ((P i).1, e i)) t l (fun i => (P i).2) v * frc0 (fun i => ((P i).1, e i)) t' m (fun i => (P i).2) v

theorem round0_eq (Φ : (I → Own1 n) → Own1 n → Own1 n → ℚ) (Ψ : (I → Own1 n) → Own1 n → ℚ) : pairRound0 g Φ Ψ =
    umean (Own0 n g) fun t => umean L16 fun l => ∑ t' : Own0 n g, ∑ m : L16, umean (I → Own1 n) fun P => cv2 P t t' l m *
      if t' = t ∧ m = l then Ψ P (nx0 t l) else Φ P (nx0 t l) (nx0 t' m) := by
  -- pull the target out
  have a1 : pairRound0 g Φ Ψ = umean (Own0 n g) fun t => umean L16 fun l => ∑ t' : Own0 n g, ∑ m : L16, umean (I → Own0 n g) fun p => umean (I → L16) fun r =>
      umean (I → Wd0) (fun v => frc0 p t l r v * frc0 p t' m r v) * if t' = t ∧ m = l then Ψ (fun i => nx0 (p i) (r i)) (nx0 t l) else Φ (fun i => nx0 (p i) (r i)) (nx0 t l) (nx0 t' m) := by
    unfold pairRound0
    simp only [← umean_mul_right, ← umean_sum]
    rw [umean_congr fun p => umean_congr fun r => umean_comm _, umean_congr fun p => umean_comm _, umean_comm]
    refine umean_congr fun t => ?_
    rw [umean_congr fun p => umean_congr fun r => umean_comm _, umean_congr fun p => umean_comm _, umean_comm]
  rw [a1]
  refine umean_congr fun t => umean_congr fun l => sum_congr rfl fun t' _ => sum_congr rfl fun m _ => ?_
  unfold cv2
  rw [← umean_equiv (funProdEquiv I (Fin n) (Fin g)).symm, umean_prod, ← umean_equiv (funProdEquiv I (Fin n) L16).symm (fun P => _ * _), umean_prod]
  refine umean_congr fun w => ?_
  rw [umean_comm]
  refine umean_congr fun r => ?_
  rw [← umean_mul_right]
  rfl
end P512S
