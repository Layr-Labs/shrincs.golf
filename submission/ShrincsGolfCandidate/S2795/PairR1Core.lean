import ShrincsGolfCandidate.S2795.PairR1Def
/-! Round 1: class moves, local laws on the full signature space, means of the round-2 tables. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem m1G (p : I → Own1 n) (t : Own1 n) (i : I) : i ∈ c1G p t ↔ (p i).1.val % 2 = t.1.val % 2 ∧ (p i).2 = t.2 := by simp [c1G]
theorem m1L (p : I → Own1 n) (t : Own1 n) (i : I) : i ∈ c1L p t ↔ (p i).2.val % 4 = t.2.val % 4 := by simp [c1L]
theorem m1A (p : I → Own1 n) (t : Own1 n) (i : I) : i ∈ c1A p t ↔ p i = t := by simp [c1A]
theorem c1A_sub (p : I → Own1 n) (t : Own1 n) : c1A p t ⊆ c1G p t := fun i hi => by rw [m1A] at hi; rw [m1G, hi]; exact ⟨rfl, rfl⟩
theorem c1G_sub (p : I → Own1 n) (t : Own1 n) : c1G p t ⊆ c1L p t := fun i hi => by rw [m1G] at hi; rw [m1L, hi.2]
theorem card1G (p : I → Own1 n) (t : Own1 n) : (c1G p t).card = s1A p t + s1B p t := by
  unfold s1A s1B; have := card_le_card (c1A_sub p t); omega
theorem card1L (p : I → Own1 n) (t : Own1 n) : (c1L p t).card = s1A p t + s1B p t + s1H p t := by
  rw [← card1G]; unfold s1H; have := card_le_card (c1G_sub p t); omega

/-- The second and third octal digits agree: same `x mod 4`, same leaf. -/
theorem nx_low (o t : Own1 n) (a l : L16) : (nx1 o a).2 = (nx1 t l).2 ↔ o.2.val % 4 = t.2.val % 4 ∧ a = l := by
  simp only [nx1, Prod.ext_iff, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩; omega
  · rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨rfl, rfl⟩
theorem nx_eq (o t : Own1 n) (a l : L16) : nx1 o a = nx1 t l ↔ (o.1.val % 2 = t.1.val % 2 ∧ o.2 = t.2) ∧ a = l := by
  rw [Prod.ext_iff, nx_low]
  simp only [nx1, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; omega
  · rintro ⟨⟨h1, h2⟩, h3⟩; rw [h1, h2, h3]; exact ⟨rfl, rfl, rfl⟩
/-- The last digit agrees: leaf `l` or `l + 8`. -/
theorem nx_last (o t : Own1 n) (a l : L16) : (nx1 o a).2.2 = (nx1 t l).2.2 ↔ a ∈ ({l, l + 8} : Finset L16) := by
  simp only [nx1, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_add]
  have : (8 : L16).val = 8 := rfl
  omega

theorem p8 (l : L16) : l + 8 ≠ l := by revert l; decide
theorem p88 (l : L16) : l + 8 + 8 = l := by revert l; decide
theorem d8 (l : L16) : Disjoint ({l} : Finset L16) {l + 8} := by simp [(p8 l).symm]
theorem pair8 (l : L16) : ({l, l + 8} : Finset L16) = {l} ∪ {l + 8} := insert_eq _ _

theorem compl_hs {S T : Finset I} (h : S ⊆ T) (P : Finset L16) (r : I → L16) : hs T P r = hs S P r + hs (T \ S) P r := by
  rw [← hs_union disjoint_sdiff, union_sdiff_of_subset h]

/-- **Move to round 2.** -/
theorem state1 (p : I → Own1 n) (t : Own1 n) (l : L16) (r : I → L16) :
    sA (fun i => nx1 (p i) (r i)) (nx1 t l) = hs (c1G p t) {l} r ∧
    sB (fun i => nx1 (p i) (r i)) (nx1 t l) = hs (c1L p t \ c1G p t) {l} r ∧
    sH (fun i => nx1 (p i) (r i)) (nx1 t l) = hs (c1L p t)ᶜ {l} r + hs univ {l + 8} r ∧
    (clL (fun i => nx1 (p i) (r i)) (nx1 t l)).card = hs univ {l} r + hs univ {l + 8} r := by
  have e1 : (clA (fun i => nx1 (p i) (r i)) (nx1 t l)).card = hs (c1G p t) {l} r := by
    unfold hs; congr 1; ext i; simp only [clA, mem_filter, mem_univ, true_and, nx_eq, m1G, mem_singleton]
  have e2 : (clG (fun i => nx1 (p i) (r i)) (nx1 t l)).card = hs (c1L p t) {l} r := by
    unfold hs; congr 1; ext i; simp only [clG, mem_filter, mem_univ, true_and, nx_low, m1L, mem_singleton]
  have e3 : (clL (fun i => nx1 (p i) (r i)) (nx1 t l)).card = hs univ {l} r + hs univ {l + 8} r := by
    rw [← hs_leaf (d8 l), ← pair8]
    unfold hs; congr 1; ext i; simp only [clL, mem_filter, mem_univ, true_and, nx_last]
  have s1 := compl_hs (c1G_sub p t) {l} r
  have s2 := compl_hs (subset_univ (c1L p t)) {l} r
  rw [← compl_eq_univ_sdiff] at s2
  unfold sA sB sH
  refine ⟨e1, ?_, ?_, e3⟩ <;> omega

/-! ### Coverage averaged over the words -/
noncomputable def pr1 (p : I → Own1 n) (t : Own1 n) (l : L16) (r : I → L16) : ℚ := umean (I → Wd1) fun v => frc1 p t l r v
noncomputable def pr2 (p : I → Own1 n) (t : Own1 n) (l m : L16) (r : I → L16) : ℚ := umean (I → Wd1) fun v => frc1 p t l r v * frc1 p t m r v

theorem frc1_nonneg (p : I → Own1 n) (t : Own1 n) (l : L16) (r : I → L16) (v : I → Wd1) : 0 ≤ frc1 p t l r v := frZ1_nonneg _ _ _ _
theorem pr1_nonneg (p : I → Own1 n) (t : Own1 n) (l : L16) (r : I → L16) : 0 ≤ pr1 p t l r := umean_nonneg fun _ => frc1_nonneg _ _ _ _ _
theorem pr2_nonneg (p : I → Own1 n) (t : Own1 n) (l m : L16) (r : I → L16) : 0 ≤ pr2 p t l m r :=
  umean_nonneg fun _ => mul_nonneg (frc1_nonneg _ _ _ _ _) (frc1_nonneg _ _ _ _ _)
theorem pr1_eq (p : I → Own1 n) (t : Own1 n) (l : L16) (r : I → L16) : pr1 p t l r = pz (own1 p t) l fun i => r i.val := by
  unfold pr1 frc1 pz
  rw [← umean_restrict_finset (own1 p t) (A := Wd1), ← umean_restrict_finset (c1G p t) (A := Wd1)]
theorem pr2_eq (p : I → Own1 n) (t : Own1 n) (l m : L16) (r : I → L16) : pr2 p t l m r = pz2 (own1 p t) l m fun i => r i.val := by
  unfold pr2 frc1 pz2
  rw [← umean_restrict_finset (own1 p t) (A := Wd1), ← umean_restrict_finset (c1G p t) (A := Wd1)]
theorem pr1_dep (p : I → Own1 n) (t : Own1 n) (l : L16) : Dep (c1G p t) (pr1 p t l) := fun r r' h => by
  have : (fun i : c1G p t => r i.val) = fun i => r' i.val := funext fun i => h i.val i.2
  rw [pr1_eq, pr1_eq, this]
theorem pr2_dep (p : I → Own1 n) (t : Own1 n) (l m : L16) : Dep (c1G p t) (pr2 p t l m) := fun r r' h => by
  have : (fun i : c1G p t => r i.val) = fun i => r' i.val := funext fun i => h i.val i.2
  rw [pr2_eq, pr2_eq, this]
theorem frc1_dep (p : I → Own1 n) (t : Own1 n) (l : L16) (r : I → L16) : Dep (c1A p t) (frc1 p t l r) := fun v v' h => by
  have : (fun i : own1 p t => v i.val.val) = fun i => v' i.val.val := funext fun i => h _ (by
    have := i.2; simp only [own1, mem_filter, mem_univ, true_and] at this; rwa [m1A])
  unfold frc1; rw [this]
/-- Different owners: the words are independent. -/
theorem pr1_pair (p : I → Own1 n) {t t' : Own1 n} (h : t ≠ t') (l m : L16) (r : I → L16) :
    umean (I → Wd1) (fun v => frc1 p t l r v * frc1 p t' m r v) = pr1 p t l r * pr1 p t' m r := by
  refine indep (frc1_dep p t l r) (frc1_dep p t' m r) ?_
  rw [disjoint_left]; intro i; rw [m1A, m1A]; intro h1 h2; exact h (h1.symm.trans h2)

theorem card_own1 (p : I → Own1 n) (t : Own1 n) : (own1 p t).card = s1A p t := by
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi; simpa [own1, c1A] using hi
  · intro a _ b _ h; exact Subtype.ext h
  · intro i hi; exact ⟨⟨i, c1A_sub p t hi⟩, by simpa [own1, c1A] using hi, rfl⟩
theorem hs_in (G : Finset I) (P : Finset L16) (r : I → L16) : hs univ P (fun i : G => r i.val) = hs G P r := card_in G fun i => r i ∈ P

/-- A pair value as a mean over the leaf of `t` and a sum over the leaf of `t'`. -/
theorem round_eq (Φ : (I → Owner) → Owner → Owner → ℚ) (p : I → Own1 n) (t t' : Own1 n) : pairRound1 Φ p t t' =
    umean L16 fun l => ∑ m : L16, umean (I → L16) fun r => umean (I → Wd1) (fun v => frc1 p t l r v * frc1 p t' m r v) *
      Φ (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m) := by
  unfold pairRound1
  calc _ = umean (I → L16) fun r => umean L16 fun l => ∑ m : L16, umean (I → Wd1) (fun v => frc1 p t l r v * frc1 p t' m r v) *
        Φ (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m) := umean_congr fun r => by
        rw [umean_comm]
        refine umean_congr fun l => ?_
        rw [umean_sum]
        exact sum_congr rfl fun m _ => by rw [umean_mul_right]
    _ = _ := by rw [umean_comm]; exact umean_congr fun l => umean_sum _ _

/-! ### Independence and conditioning -/
theorem indep2 {A B C : Type} [Fintype A] [Nonempty A] {S T : Finset I} {f : (I → A) → B} {g : (I → A) → C} (hf : Dep S f) (hg : Dep T g)
    (h : Disjoint S T) (Ψ : B → C → ℚ) : umean (I → A) (fun r => Ψ (f r) (g r)) = umean (I → A) fun r => umean (I → A) fun r' => Ψ (f r) (g r') := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have : Nonempty A := ⟨a⟩
  have e1 : ∀ (g1 : S → A) (g2 : {i : I // i ∉ S} → A), f (fun i => if hi : i ∈ S then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) =
      f (fun i => if hi : i ∈ S then g1 ⟨i, hi⟩ else a) := fun g1 g2 => hf _ _ fun i hi => by simp [hi]
  have e2 : ∀ (g1 : S → A) (g2 : {i : I // i ∉ S} → A), g (fun i => if hi : i ∈ S then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) =
      g (fun i => if hi : i ∈ S then a else g2 ⟨i, hi⟩) := fun g1 g2 => hg _ _ fun i hi => by
        have : i ∉ S := fun h' => disjoint_left.mp h h' hi
        simp [this]
  have e3 : ∀ b : B, umean (I → A) (fun r' => Ψ b (g r')) = umean ({i : I // i ∉ S} → A) fun g2 => Ψ b (g fun i => if hi : i ∈ S then a else g2 ⟨i, hi⟩) :=
    fun b => by rw [umean_split_finset S]; simp_rw [e2, umean_const]
  simp_rw [e3]
  rw [umean_split_finset S, umean_split_finset S (fun r => umean _ fun g2 => _)]
  simp_rw [e1, e2, umean_const]

theorem mean_bin (P : Finset L16) (T : Finset I) (F : ℕ → ℚ) :
    umean (I → L16) (fun r => F (hs T P r)) = bin T.card (P.card / 16) (Pᶜ.card / 16) F := by
  induction T using Finset.induction_on generalizing F with
  | empty => simp [hs, bin, umean_const]
  | insert i T hi ih =>
    rw [mean_upd i, card_insert_of_notMem hi, bin_succ, ← ih, ← ih]
    simp only [hs_insert hi]
    unfold umean
    rw [← sum_add_sum_compl P, sum_congr (s₁ := P) rfl fun a ha => by rw [if_pos ha],
      sum_congr (s₁ := Pᶜ) rfl fun a ha => by rw [if_neg (mem_compl.mp ha)]]
    simp only [sum_const, nsmul_eq_mul, add_zero, Fintype.card_fin]; push_cast; ring

theorem sum_w3 {P Q : Finset L16} (h : Disjoint P Q) (x y z : ℚ) : ∑ a, w3 P Q x y z a = P.card * x + Q.card * y + (16 - P.card - Q.card) * z := by
  have e : ∀ a, w3 P Q x y z a = z + (if a ∈ P then x - z else 0) + (if a ∈ Q then y - z else 0) := fun a => by
    by_cases h1 : a ∈ P
    · have := disjoint_left.mp h h1; simp [w3, h1, this]
    · by_cases h2 : a ∈ Q <;> simp [w3, h1, h2]
  simp only [e, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  push_cast; ring

/-- Mean of the weight product over a class. -/
theorem mean_w3 {P Q : Finset L16} (h : Disjoint P Q) (x y z : ℚ) (S : Finset I) :
    umean (I → L16) (fun r => x ^ hs S P r * y ^ hs S Q r * z ^ (S.card - hs S P r - hs S Q r)) =
      ((P.card * x + Q.card * y + (16 - P.card - Q.card) * z) / 16) ^ S.card := by
  simp_rw [← w3_prod h]
  rw [mean_w]; unfold umean; rw [sum_w3 h]; simp

theorem mean_tri1 {l m : L16} (h : l ≠ m) (φ : L16 → ℚ) (hl : φ l = 1) (hm : φ m = 1) (S : Finset I) (F : ℕ → ℕ → ℚ) :
    umean (I → L16) (fun r => (∏ i ∈ S, φ (r i)) * F (hs S {l} r) (hs S {m} r)) =
      tri S.card (1 / 16) (1 / 16) (((∑ a, φ a) - 2) / 16) F := by
  have d : Disjoint ({l} : Finset L16) {m} := by simpa using h
  rw [mean_tri d]
  have : ∑ a, φ a = φ l + φ m + ∑ a ∈ ({l} ∪ {m})ᶜ, φ a := by rw [← sum_add_sum_compl ({l} ∪ {m}), sum_union d]; simp
  rw [this, hl, hm]; simp only [sum_singleton, hl, hm, Fintype.card_fin]; push_cast; congr 1; ring

/-- Value of a round-2 table for `x` hits of the group; `H` and `O` are the other classes. -/
def Zt (U : Tab) (H O : Finset I) (l : L16) (x : ℕ) (r : I → L16) : ℚ := U x (hs H {l} r) (hs H {l + 8} r + hs O {l, l + 8} r)

theorem Zt_dep (U : Tab) (H O : Finset I) (l : L16) (x : ℕ) : Dep (H ∪ O) (Zt U H O l x) := fun r r' h => by
  have h1 : ∀ i ∈ H, r i = r' i := fun i hi => h i (mem_union_left _ hi)
  have h2 : ∀ i ∈ O, r i = r' i := fun i hi => h i (mem_union_right _ hi)
  unfold Zt; rw [hs_dep H _ r r' h1, hs_dep H _ r r' h1, hs_dep O _ r r' h2]

theorem card2 {l m : L16} (h : l ≠ m) : ({l, m} : Finset L16).card = 2 := card_pair h

theorem mean_Zt (U : Tab) {H O : Finset I} (d : Disjoint H O) {l m : L16} (h1 : m ≠ l) (h2 : m ≠ l + 8) (κ : ℚ) (x : ℕ) :
    umean (I → L16) (fun r => κ ^ hs H {m, m + 8} r * Zt U H O l x r) = b16 ((12 + 2 * κ) / 16) U x H.card O.card := by
  have d2 : Disjoint ({l, l + 8} : Finset L16) {m, m + 8} := by revert h1 h2; revert l m; decide
  have e := indep2 (f := fun r => (hs H {m, m + 8} r, hs H {l} r, hs H {l + 8} r)) (g := hs O {l, l + 8}) (S := H) (T := O)
    (fun r r' h => by simp only [hs_dep H _ r r' h]) (hs_dep O _) d fun a k => κ ^ a.1 * U x a.2.1 (a.2.2 + k)
  unfold Zt
  rw [e]
  simp only [umean_mul_left]
  have b : ∀ j i, umean (I → L16) (fun r' => U x j (i + hs O {l, l + 8} r')) = bin O.card (1 / 8) (7 / 8) fun k => U x j (i + k) := fun j i => by
    rw [mean_bin {l, l + 8} O fun k => U x j (i + k), card_compl, card2 (p8 l).symm]; norm_num
  simp only [b]
  have c := mean_tri1 (p8 l).symm (w3 {l, l + 8} {m, m + 8} 1 κ 1) (by simp [w3]) (by simp [w3]) H fun j i => bin O.card (1 / 8) (7 / 8) fun k => U x j (i + k)
  simp only [w3_prod d2, one_pow, one_mul, mul_one] at c
  rw [c, sum_w3 d2, card2 (p8 l).symm, card2 (p8 m).symm]
  unfold b16; congr 1; push_cast; ring

theorem mean_Z0 (U : Tab) {H O : Finset I} (d : Disjoint H O) (l : L16) (x : ℕ) :
    umean (I → L16) (Zt U H O l x) = b16 (14 / 16) U x H.card O.card := by
  have := mean_Zt U d (l := l) (m := l + 1) (by revert l; decide) (by revert l; decide) 1 x
  simp only [one_pow, one_mul] at this
  rw [this]; norm_num

/-- Table steps. -/
theorem y_mono {q : ℕ} {Y : Tab} (h : YOk q Y) (x : ℕ) {j j' k k' : ℕ} (hj : j ≤ j') (hk : k ≤ k') (hq : x + j' + k' ≤ q) : Y x j k ≤ Y x j' k' := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : Y x j k ≤ Y x (j + a) k := by
    clear hj hk
    induction a with
    | zero => exact le_rfl
    | succ a ih => exact (ih (by omega)).trans (h.mb _ _ _ (by omega))
  refine h1.trans ?_
  clear h1 hk
  induction b with
  | zero => exact le_rfl
  | succ b ih => exact (ih (by omega)).trans (h.mh _ _ _ (by omega))
theorem h_add {q : ℕ} {κ : ℚ} {U : Tab} (T : HClo q κ U) {a b h : ℕ} : ∀ i, a + b + h + i ≤ q → U a b (h + i) ≤ κ ^ i * U a b h
  | 0, _ => by simp
  | i + 1, hq => calc _ ≤ κ * U a b (h + i) := T.clo a b (h + i) (by omega)
      _ ≤ κ * (κ ^ i * U a b h) := mul_le_mul_of_nonneg_left (h_add T i (by omega)) (zero_le_one.trans T.k1)
      _ = _ := by ring

theorem hs_pair (S : Finset I) (l : L16) (r : I → L16) : hs S {l, l + 8} r = hs S {l} r + hs S {l + 8} r := by rw [pair8, hs_leaf (d8 l)]

theorem Zt_up {q : ℕ} {Y : Tab} (hY : YOk q Y) {H O : Finset I} {l : L16} {x : ℕ} (hq : x + H.card + O.card ≤ q) {P : Finset L16} (hP : {l, l + 8} ⊆ P) :
    Up P (Zt Y H O l x) := fun r i a b hb => by
  have h0 : b ∉ ({l, l + 8} : Finset L16) := fun h => hb (hP h)
  have h1 : b ∉ ({l} : Finset L16) := fun h => h0 (by rw [pair8]; exact mem_union_left _ h)
  have h2 : b ∉ ({l + 8} : Finset L16) := fun h => h0 (by rw [pair8]; exact mem_union_right _ h)
  unfold Zt
  have c1 := hs_le H {l, l + 8} (update r i a)
  have c2 := hs_le O {l, l + 8} (update r i a)
  rw [hs_pair] at c1
  exact y_mono hY x (hs_up H _ r i a b h1) (add_le_add (hs_up H _ r i a b h2) (hs_up O _ r i a b h0)) (by omega)
theorem Zt_nn {q : ℕ} {Y : Tab} (hY : ∀ a b h, a + b + h ≤ q → 0 ≤ Y a b h) {H O : Finset I} {l : L16} {x : ℕ} (hq : x + H.card + O.card ≤ q) (r : I → L16) :
    0 ≤ Zt Y H O l x r := by
  have c1 := hs_le H {l, l + 8} r
  have c2 := hs_le O {l, l + 8} r
  rw [hs_pair] at c1
  exact hY _ _ _ (by omega)

/-- Two leaf pairs: negative association. -/
theorem Zt_neg {q : ℕ} {Y : Tab} (hY : YOk q Y) {H O : Finset I} {l m : L16} (h1 : m ≠ l) (h2 : m ≠ l + 8) {x z : ℕ}
    (hx : x + H.card + O.card ≤ q) (hz : z + H.card + O.card ≤ q) :
    umean (I → L16) (fun r => Zt Y H O l x r * Zt Y H O m z r) ≤ umean (I → L16) (Zt Y H O l x) * umean (I → L16) (Zt Y H O m z) :=
  na {l, l + 8} (H ∪ O) (Zt_dep _ _ _ _ _) (Zt_dep _ _ _ _ _) (Zt_up hY hx subset_rfl) (Zt_up hY hz (by revert h1 h2; revert l m; decide))

/-! ### Splitting over the hits of the group -/
theorem split1 {G T : Finset I} (d : Disjoint G T) (l : L16) {c : (I → L16) → ℚ} (hc : Dep G c) {R : ℕ → (I → L16) → ℚ} (hR : ∀ x, Dep T (R x)) :
    umean (I → L16) (fun r => c r * R (hs G {l} r) r) =
      ∑ x ∈ range (G.card + 1), umean (I → L16) (fun r => if hs G {l} r = x then c r else 0) * umean (I → L16) (R x) := by
  have e : ∀ r, c r * R (hs G {l} r) r = ∑ x ∈ range (G.card + 1), (if hs G {l} r = x then c r else 0) * R x r := fun r => by
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.lt_succ_of_le (hs_le G _ r)))]
  rw [umean_congr e, umean_sum]
  exact sum_congr rfl fun x _ => indep (fun r r' h => by rw [hs_dep G _ r r' h, hc r r' h]) (hR x) d

theorem split2 {G T : Finset I} (d : Disjoint G T) {l m : L16} (hlm : l ≠ m) {c : (I → L16) → ℚ} (hc : Dep G c) {R : ℕ → ℕ → (I → L16) → ℚ} (hR : ∀ x z, Dep T (R x z)) :
    umean (I → L16) (fun r => c r * R (hs G {l} r) (hs G {m} r) r) = ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1),
      umean (I → L16) (fun r => if hs G {l} r = x ∧ hs G {m} r = z then c r else 0) * umean (I → L16) (R x z) := by
  have e : ∀ r, c r * R (hs G {l} r) (hs G {m} r) r = ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1),
      (if hs G {l} r = x ∧ hs G {m} r = z then c r else 0) * R x z r := fun r => by
    have b := hs_le G ({l} ∪ {m}) r
    rw [hs_leaf (by simpa using hlm)] at b
    rw [sum_eq_single (hs G {l} r), sum_eq_single (hs G {m} r)]
    · simp
    · intro z _ h; simp [h.symm]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
    · intro x _ h; exact sum_eq_zero fun z _ => by simp [h.symm]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  rw [umean_congr e, umean_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [umean_sum]
  exact sum_congr rfl fun z _ => indep (fun r r' h => by rw [hs_dep G _ r r' h, hs_dep G _ r r' h, hc r r' h]) (hR x z) d

/-- Two groups. -/
theorem splitG {G G' T : Finset I} (dG : Disjoint G G') (d : Disjoint (G ∪ G') T) (l m : L16) {c c' : (I → L16) → ℚ} (hc : Dep G c) (hc' : Dep G' c')
    {R : ℕ → ℕ → (I → L16) → ℚ} (hR : ∀ x z, Dep T (R x z)) :
    umean (I → L16) (fun r => c r * c' r * R (hs G {l} r) (hs G' {m} r) r) = ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G'.card + 1),
      umean (I → L16) (fun r => if hs G {l} r = x then c r else 0) * umean (I → L16) (fun r => if hs G' {m} r = z then c' r else 0) *
        umean (I → L16) (R x z) := by
  have e : ∀ r, c r * c' r * R (hs G {l} r) (hs G' {m} r) r = ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G'.card + 1),
      (if hs G {l} r = x then c r else 0) * (if hs G' {m} r = z then c' r else 0) * R x z r := fun r => by
    rw [sum_eq_single (hs G {l} r), sum_eq_single (hs G' {m} r)]
    · simp
    · intro z _ h; simp [h.symm]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hs_le G' _ r))) h
    · intro x _ h; exact sum_eq_zero fun z _ => by simp [h.symm]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hs_le G _ r))) h
  rw [umean_congr e, umean_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [umean_sum]
  refine sum_congr rfl fun z _ => ?_
  have D1 : Dep G fun r => if hs G {l} r = x then c r else 0 := fun r r' h => by simp only [hs_dep G _ r r' h, hc r r' h]
  have D2 : Dep G' fun r => if hs G' {m} r = z then c' r else 0 := fun r r' h => by simp only [hs_dep G' _ r r' h, hc' r r' h]
  rw [indep (D1.mul D2) (hR x z) d, indep D1 D2 dG]
end P512S
