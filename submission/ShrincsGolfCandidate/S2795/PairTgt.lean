import ShrincsGolfCandidate.S2795.PairInd
/-! One target: the local laws on the full signature space, the bound `alK`. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Coverage averaged over the words. -/
noncomputable def pr (p : I → Owner) (t : Owner) (l : Leaf) (r : I → Leaf) : ℚ := umean (I → Wd) fun v => frc p t l r v

theorem pr_nonneg (p : I → Owner) (t : Owner) (l : Leaf) (r : I → Leaf) : 0 ≤ pr p t l r := umean_nonneg fun _ => frZ_nonneg _ _ _ _

theorem pr_eq (p : I → Owner) (t : Owner) (l : Leaf) (r : I → Leaf) :
    pr p t l r = umean (ownM p t → Wd) fun v => frZ (ownM p t) l (fun i => r i.val) v := by
  unfold pr frc
  rw [← umean_restrict_finset (ownM p t) (A := Wd), ← umean_restrict_finset (clG p t) (A := Wd)]

theorem pr_dep (p : I → Owner) (t : Owner) (l : Leaf) : Dep (clG p t) (pr p t l) := fun r r' h => by
  have : (fun i : clG p t => r i.val) = fun i => r' i.val := funext fun i => h i.val i.2
  rw [pr_eq, pr_eq, this]

theorem frc_dep (p : I → Owner) (t : Owner) (l : Leaf) (r : I → Leaf) : Dep (clA p t) (frc p t l r) := fun v v' h => by
  have : (fun i : ownM p t => v i.val.val) = fun i => v' i.val.val := funext fun i => h _ (by
    have := i.2; simp only [ownM, mem_filter, mem_univ, true_and] at this; simpa [clA] using this)
  unfold frc; rw [this]

theorem pr_pair (p : I → Owner) {t t' : Owner} (h : t ≠ t') (l m : Leaf) (r : I → Leaf) :
    umean (I → Wd) (fun v => frc p t l r v * frc p t' m r v) = pr p t l r * pr p t' m r := by
  refine indep (frc_dep p t l r) (frc_dep p t' m r) ?_
  rw [disjoint_left]; intro i; simp only [clA, mem_filter, mem_univ, true_and]; intro h1 h2; exact h (h1.symm.trans h2)

theorem card_G (p : I → Owner) (t : Owner) : (clG p t).card = sA p t + sB p t := by
  unfold sA sB; have := card_le_card (clA_sub p t); omega

theorem pr_K1 {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} (h1 : K1OK q K1) (p : I → Owner) (t : Owner) (l : Leaf) {x : ℕ}
    (hx : x ≤ (clG p t).card) :
    umean (I → Leaf) (fun r => if hc (clG p t) l r = x then pr p t l r else 0) ≤ K1 (sA p t) (sB p t) x := by
  have c : Fintype.card (clG p t) = (clG p t).card := Fintype.card_coe _
  have := h1 (clG p t) (ownM p t) l x (by rw [c, ← hI]; exact card_le_univ _) (by rw [c]; exact hx)
  rw [c, card_ownM] at this
  refine le_trans (le_of_eq ?_) this
  rw [← umean_restrict_finset (clG p t) (A := Leaf)]
  refine umean_congr fun r => ?_
  rw [pr_eq, card_in (clG p t) fun i => r i = l]
  unfold hc
  split_ifs
  · rfl
  · rw [umean_const]

theorem pr_KD {q : ℕ} (hI : Fintype.card I = q) {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hD : KDOK q KD) (p : I → Owner) (t : Owner) {l m : Leaf}
    (h : l ≠ m) {x y : ℕ} (hx : x + y ≤ (clG p t).card) :
    umean (I → Leaf) (fun r => if hc (clG p t) l r = x ∧ hc (clG p t) m r = y then pr p t l r else 0) ≤
      KD (dvl l m) (sA p t) (sB p t) x y := by
  have c : Fintype.card (clG p t) = (clG p t).card := Fintype.card_coe _
  have := hD (clG p t) (ownM p t) l m x y h (by rw [c, ← hI]; exact card_le_univ _) (by rw [c]; exact hx)
  rw [c, card_ownM] at this
  refine le_trans (le_of_eq ?_) this
  rw [← umean_restrict_finset (clG p t) (A := Leaf)]
  refine umean_congr fun r => ?_
  rw [pr_eq, card_in (clG p t) fun i => r i = l, card_in (clG p t) fun i => r i = m]
  unfold hc
  split_ifs
  · rfl
  · rw [umean_const]

/-- Group part of one target: `X` hits at `l`, weight `κ` at `m`. -/
noncomputable def gU (p : I → Owner) (t : Owner) (l m : Leaf) (κ : ℚ) (X : ℕ) (r : I → Leaf) : ℚ :=
  if hc (clG p t) l r = X then pr p t l r * κ ^ hc (clG p t) m r else 0
/-- Last-leaf part of one target: `J` hits at `l`, weight `κ` at `m`. -/
noncomputable def gV (p : I → Owner) (t : Owner) (l m : Leaf) (κ : ℚ) (J : ℕ) (r : I → Leaf) : ℚ :=
  if hc (clL p t \ clG p t) l r = J then κ ^ hc (clL p t \ clG p t) m r else 0

theorem gU_dep (p : I → Owner) (t : Owner) (l m : Leaf) (κ : ℚ) (X : ℕ) : Dep (clG p t) (gU p t l m κ X) := fun r r' h => by
  unfold gU; rw [hc_dep _ l r r' h, hc_dep _ m r r' h, pr_dep p t l r r' h]
theorem gV_dep (p : I → Owner) (t : Owner) (l m : Leaf) (κ : ℚ) (J : ℕ) : Dep (clL p t \ clG p t) (gV p t l m κ J) := fun r r' h => by
  unfold gV; rw [hc_dep _ l r r' h, hc_dep _ m r r' h]
theorem gU_nonneg (p : I → Owner) (t : Owner) (l m : Leaf) {κ : ℚ} (k : 0 ≤ κ) (X : ℕ) (r : I → Leaf) : 0 ≤ gU p t l m κ X r := by
  unfold gU; have := pr_nonneg p t l r; split_ifs <;> positivity
theorem gV_nonneg (p : I → Owner) (t : Owner) (l m : Leaf) {κ : ℚ} (k : 0 ≤ κ) (X : ℕ) (r : I → Leaf) : 0 ≤ gV p t l m κ X r := by
  unfold gV; split_ifs <;> positivity

theorem gU_le {q : ℕ} (hI : Fintype.card I = q) {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hD : KDOK q KD) (p : I → Owner) (t : Owner) {l m : Leaf}
    (h : l ≠ m) {κ : ℚ} (k : 0 ≤ κ) {X : ℕ} (hX : X ≤ (clG p t).card) :
    umean (I → Leaf) (gU p t l m κ X) ≤ mK KD κ (dvl l m) (sA p t) (sB p t) X := by
  have e : ∀ r, gU p t l m κ X r = ∑ y ∈ range (sA p t + sB p t - X + 1),
      κ ^ y * if hc (clG p t) l r = X ∧ hc (clG p t) m r = y then pr p t l r else 0 := fun r => by
    have h2 := hc_two (clG p t) h r
    rw [card_G] at h2
    unfold gU
    by_cases hx : hc (clG p t) l r = X
    · rw [if_pos hx, sum_eq_single (hc (clG p t) m r)]
      · rw [if_pos ⟨hx, rfl⟩, mul_comm]
      · intro y _ hy; rw [if_neg fun h => hy h.2.symm, mul_zero]
      · intro hn; exact absurd (mem_range.mpr (by omega)) hn
    · rw [if_neg hx]; exact (sum_eq_zero fun y _ => by rw [if_neg fun h => hx h.1, mul_zero]).symm
  rw [umean_congr e, umean_sum]
  unfold mK
  refine sum_le_sum fun y hy => ?_
  rw [umean_mul_left]
  rw [card_G] at hX
  have := mem_range.mp hy
  exact mul_le_mul_of_nonneg_left (pr_KD hI hD p t h (by rw [card_G]; omega)) (by positivity)

/-- The table, constant from the cap on. -/
def cap (q : ℕ) (F : Tab) (X J k : ℕ) : ℚ := F X J (min k (q - X - J))

theorem cap_nonneg {q : ℕ} {κ : ℚ} {F : Tab} (T : TabOk q κ F) {X J : ℕ} (h : X + J ≤ q) (k : ℕ) : 0 ≤ cap q F X J k :=
  T.nn _ _ _ (by omega)
theorem cap_mono {q : ℕ} {κ : ℚ} {F : Tab} (T : TabOk q κ F) {X J : ℕ} (h : X + J ≤ q) : Monotone (cap q F X J) :=
  monotone_nat_of_le_succ fun k => by
    unfold cap
    by_cases hk : k + 1 ≤ q - X - J
    · rw [min_eq_left hk, min_eq_left (by omega)]; exact T.mono _ _ _ (by omega)
    · rw [min_eq_right (by omega : q - X - J ≤ k + 1), min_eq_right (by omega)]
theorem cap_clo {q : ℕ} {κ : ℚ} {F : Tab} (T : TabOk q κ F) {X J : ℕ} (h : X + J ≤ q) (k : ℕ) :
    cap q F X J (k + 1) ≤ κ * cap q F X J k := by
  have n := cap_nonneg T h k
  unfold cap at n ⊢
  by_cases hk : k + 1 ≤ q - X - J
  · rw [min_eq_left hk, min_eq_left (by omega)]; exact T.clo _ _ _ (by omega)
  · rw [min_eq_right (by omega : q - X - J ≤ k + 1)]
    rw [min_eq_right (by omega)] at n ⊢
    exact le_mul_of_one_le_left n T.k1
theorem cap_add {q : ℕ} {κ : ℚ} {F : Tab} (T : TabOk q κ F) {X J : ℕ} (h : X + J ≤ q) (k n : ℕ) :
    cap q F X J (k + n) ≤ κ ^ n * cap q F X J k := by
  have k0 : 0 ≤ κ := zero_le_one.trans T.k1
  induction n with
  | zero => simp
  | succ n ih => calc _ ≤ κ * cap q F X J (k + n) := cap_clo T h _
      _ ≤ κ * (κ ^ n * cap q F X J k) := mul_le_mul_of_nonneg_left ih k0
      _ = _ := by ring

theorem card_L (p : I → Owner) (t : Owner) : (clL p t).card = sA p t + sB p t + sH p t := by
  rw [← card_G]; unfold sH; have := card_le_card (clG_sub p t); omega
theorem card_H (p : I → Owner) (t : Owner) : (clL p t \ clG p t).card = sH p t := card_sdiff_of_subset (clG_sub p t)

/-- **One-target bound.** `C` lies outside the last-leaf class. -/
theorem one {q : ℕ} (hI : Fintype.card I = q) {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hD : KDOK q KD) (p : I → Owner) (t : Owner) {l m : Leaf}
    (h : l ≠ m) {κ : ℚ} {F : Tab} (T : TabOk q κ F) {C : Finset I} (hC : C ⊆ (clL p t)ᶜ) :
    ∑ X ∈ range ((clG p t).card + 1), ∑ J ∈ range (sH p t + 1), umean (I → Leaf) (gU p t l m κ X) * umean (I → Leaf) (gV p t l m κ J) *
      umean (I → Leaf) (fun r => cap q F X J (hc C l r)) ≤ alK KD κ F q (dvl l m) (sA p t) (sB p t) (sH p t) := by
  have k0 : 0 ≤ κ := zero_le_one.trans T.k1
  have cL := card_L p t
  have cU : (clL p t).card ≤ q := hI ▸ card_le_univ _
  have cG := card_G p t
  unfold alK
  rw [cG]
  refine sum_le_sum fun X hX => ?_
  have hX' := mem_range.mp hX
  unfold barK
  rw [mul_sum]
  refine sum_le_sum fun J hJ => ?_
  have hJ' := mem_range.mp hJ
  have hs : X + J ≤ q := by omega
  have eV : umean (I → Leaf) (gV p t l m κ J) = ((sH p t).choose J : ℚ) * (6 + κ) ^ (sH p t - J) / 8 ^ sH p t := by
    unfold gV; rw [mean_two _ h, card_H]
  have o : (clL p t)ᶜ.card = q - sA p t - sB p t - sH p t := by rw [card_compl, hI]; omega
  have eF : umean (I → Leaf) (fun r => cap q F X J (hc C l r)) ≤
      ∑ k ∈ range (q - sA p t - sB p t - sH p t + 1), (bw (q - sA p t - sB p t - sH p t) k : ℚ) / 8 ^ (q - sA p t - sB p t - sH p t) * F X J k := by
    refine (umean_mono fun r => cap_mono T hs (hc_mono hC l r)).trans (le_of_eq ?_)
    rw [mean_hc _ l (cap q F X J), o]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    unfold cap; rw [min_eq_left (by omega)]
  rw [eV, mul_assoc]
  exact mul_le_mul (gU_le hI hD p t h k0 (by omega)) (mul_le_mul_of_nonneg_left eF (by positivity))
    (mul_nonneg (by positivity) (umean_nonneg fun r => cap_nonneg T hs _))
    ((umean_nonneg fun r => gU_nonneg p t l m k0 X r).trans (gU_le hI hD p t h k0 (by omega)))
end P512S
