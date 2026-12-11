import ShrincsGolfCandidate.S2795.PairM2Def
/-! Step M2: proof. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Mean over the hits of `h` and of `o` signatures. -/
def mb (F : ℕ → ℕ → ℚ) (h o : ℕ) : ℚ := ∑ j ∈ range (h + 1), (bw h j : ℚ) / 8 ^ h * ∑ k ∈ range (o + 1), (bw o k : ℚ) / 8 ^ o * F j k

theorem barK_one (F : Tab) (x h o : ℕ) : barK 1 F x h o = mb (F x) h o := by
  unfold barK mb bw; refine sum_congr rfl fun j _ => ?_; norm_num

theorem bw_nn (n k : ℕ) : (0 : ℚ) ≤ (bw n k : ℚ) / 8 ^ n := by positivity

theorem mean_hc2 {S T : Finset I} (d : Disjoint S T) (l : Leaf) (F : ℕ → ℕ → ℚ) :
    umean (I → Leaf) (fun r => F (hc S l r) (hc T l r)) = mb F S.card T.card := by
  have e : ∀ r : I → Leaf, F (hc S l r) (hc T l r) = ∑ j ∈ range (S.card + 1), (if hc S l r = j then 1 else 0) * F j (hc T l r) := fun r => by
    rw [sum_eq_single (hc S l r)]
    · simp
    · intro j _ h; simp [h.symm]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le S l r))) h
  rw [umean_congr e, umean_sum]
  unfold mb
  have e2 := mean_hc S l fun n => ∑ j ∈ range (S.card + 1), (if n = j then 1 else 0) * ∑ k ∈ range (T.card + 1), (bw T.card k : ℚ) / 8 ^ T.card * F j k
  have e3 : ∀ n ∈ range (S.card + 1), ∑ j ∈ range (S.card + 1), (if n = j then 1 else 0) * ∑ k ∈ range (T.card + 1), (bw T.card k : ℚ) / 8 ^ T.card * F j k =
      ∑ k ∈ range (T.card + 1), (bw T.card k : ℚ) / 8 ^ T.card * F n k := fun n hn => by
    rw [sum_eq_single n]
    · simp
    · intro j _ h; simp [h.symm]
    · intro h; exact absurd hn h
  rw [sum_congr rfl fun n hn => by rw [e3 n hn]] at e2
  rw [← e2, umean_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [indep (S := S) (T := T) (f := fun r => if hc S l r = j then (1 : ℚ) else 0) (g := fun r => F j (hc T l r))
    ((hc_dep S l).comp fun n => if n = j then (1 : ℚ) else 0) ((hc_dep T l).comp (F j)) d, mean_hc, umean_mul_right]

/-- Hits of two disjoint sets at two different leaves: negative association for increasing functions. -/
theorem neg2 {S T : Finset I} (d : Disjoint S T) {l m : Leaf} (h : l ≠ m) {F G : ℕ → ℕ → ℚ}
    (Fj : ∀ k, Monotone fun j => F j k) (Fk : ∀ j, Monotone (F j)) (Gj : ∀ k, Monotone fun j => G j k) (Gk : ∀ j, Monotone (G j)) :
    umean (I → Leaf) (fun r => F (hc S l r) (hc T l r) * G (hc S m r) (hc T m r)) ≤ mb F S.card T.card * mb G S.card T.card := by
  let av : (ℕ → ℕ → ℚ) → ℕ → ℚ := fun F j => ∑ k ∈ range (T.card + 1), (bw T.card k : ℚ) / 8 ^ T.card * F j k
  have avm : ∀ F : ℕ → ℕ → ℚ, (∀ k, Monotone fun j => F j k) → Monotone (av F) := fun F hF a b hab =>
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hF k hab) (bw_nn _ _)
  let N := range (S.card + 1)
  let ind : ℕ × ℕ → (I → Leaf) → ℚ := fun z r => if hc S l r = z.1 ∧ hc S m r = z.2 then 1 else 0
  have iD : ∀ z, Dep S (ind z) := fun z r r' e => by simp only [ind]; rw [hc_dep S l r r' e, hc_dep S m r r' e]
  have i0 : ∀ z r, 0 ≤ ind z r := fun z r => by simp only [ind]; split_ifs <;> norm_num
  have ex : ∀ (r : I → Leaf) (Q : ℕ → ℕ → ℚ), Q (hc S l r) (hc S m r) = ∑ z ∈ N ×ˢ N, ind z r * Q z.1 z.2 := fun r Q => by
    rw [sum_eq_single (hc S l r, hc S m r)]
    · simp [ind]
    · rintro ⟨x, y⟩ _ hn
      have : ¬ (hc S l r = x ∧ hc S m r = y) := fun ⟨h1, h2⟩ => hn (by rw [h1, h2])
      simp [ind, this]
    · intro hn
      exact absurd (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hc_le S l r)), mem_range.mpr (Nat.lt_succ_of_le (hc_le S m r))⟩) hn
  calc _ = ∑ z ∈ N ×ˢ N, umean (I → Leaf) (ind z) * umean (I → Leaf) (fun r => F z.1 (hc T l r) * G z.2 (hc T m r)) := by
        rw [umean_congr fun r => ex r fun a b => F a (hc T l r) * G b (hc T m r), umean_sum]
        refine sum_congr rfl fun z _ => indep (iD z) (fun r r' e => ?_) d
        show F z.1 _ * G z.2 _ = _
        rw [hc_dep T l r r' e, hc_dep T m r r' e]
    _ ≤ ∑ z ∈ N ×ˢ N, umean (I → Leaf) (ind z) * (av F z.1 * av G z.2) := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (umean_nonneg (i0 z))
        have := mean_neg T h (Fk z.1) (Gk z.2)
        rw [mean_hc, mean_hc] at this; exact this
    _ = umean (I → Leaf) fun r => av F (hc S l r) * av G (hc S m r) := by
        rw [umean_congr fun r => ex r fun a b => av F a * av G b, umean_sum]
        exact sum_congr rfl fun z _ => by rw [umean_mul_right]
    _ ≤ _ := by
        have := mean_neg S h (avm F Fj) (avm G Gj)
        rw [mean_hc, mean_hc] at this; exact this

/-- Table row extended to a function that increases everywhere. -/
def ext2 (Y : Tab) (x H O : ℕ) (j k : ℕ) : ℚ := Y x (min j H) (min k O)

theorem ext2_mono {q : ℕ} {Y : Tab} (hY : YOk q Y) {x H O : ℕ} (hq : x + H + O ≤ q) :
    (∀ j k, 0 ≤ ext2 Y x H O j k) ∧ (∀ k, Monotone fun j => ext2 Y x H O j k) ∧ ∀ j, Monotone (ext2 Y x H O j) := by
  refine ⟨fun j k => hY.nn _ _ _ (by omega), fun k => monotone_nat_of_le_succ fun j => ?_, fun j => monotone_nat_of_le_succ fun k => ?_⟩
  · simp only [ext2]
    rcases Nat.lt_or_ge j H with h | h
    · rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]; exact hY.mb _ _ _ (by omega)
    · rw [min_eq_right h, min_eq_right (h.trans (Nat.le_succ j))]
  · simp only [ext2]
    rcases Nat.lt_or_ge k O with h | h
    · rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]; exact hY.mh _ _ _ (by omega)
    · rw [min_eq_right h, min_eq_right (h.trans (Nat.le_succ k))]

theorem mb_ext2 (Y : Tab) (x H O : ℕ) : mb (ext2 Y x H O) H O = barK 1 Y x H O := by
  rw [barK_one]
  refine sum_congr rfl fun j hj => ?_
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [ext2, min_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj)), min_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hk))]

theorem mb_nonneg {F : ℕ → ℕ → ℚ} {h o : ℕ} (F0 : ∀ j ≤ h, ∀ k ≤ o, 0 ≤ F j k) : 0 ≤ mb F h o :=
  sum_nonneg fun j hj => mul_nonneg (bw_nn _ _) (sum_nonneg fun k hk => mul_nonneg (bw_nn _ _)
    (F0 j (Nat.lt_succ_iff.mp (mem_range.mp hj)) k (Nat.lt_succ_iff.mp (mem_range.mp hk))))

/-- Leaf pair `l ≠ m`, with `x` and `u` hits of the group. -/
noncomputable def gJ (p : I → Owner) (t t' : Owner) (l m : Leaf) (x u : ℕ) (r : I → Leaf) : ℚ :=
  if hc (clG p t) l r = x ∧ hc (clG p t) m r = u then pr p t l r * pr p t' m r else 0

theorem pr_KS {q : ℕ} (hI : Fintype.card I = q) {KS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hS : KSOK q KS) (p : I → Owner) (t : Owner) {l m : Leaf}
    (h : l ≠ m) {x y : ℕ} (hx : x + y ≤ (clG p t).card) :
    umean (I → Leaf) (fun r => if hc (clG p t) l r = x ∧ hc (clG p t) m r = y then pr p t l r ^ 2 else 0) ≤
      KS (dvl l m) (sA p t) (sB p t) x y := by
  have c : Fintype.card (clG p t) = (clG p t).card := Fintype.card_coe _
  have := hS (clG p t) (ownM p t) l m x y h (by rw [c, ← hI]; exact card_le_univ _) (by rw [c]; exact hx)
  rw [c, card_ownM] at this
  refine le_trans (le_of_eq ?_) this
  rw [← umean_restrict_finset (clG p t) (A := Leaf)]
  refine umean_congr fun r => ?_
  rw [pr_eq, card_in (clG p t) fun i => r i = l, card_in (clG p t) fun i => r i = m]
  rfl

/-- Sum over the other leaves, then Cauchy-Schwarz over leaf and signatures together. -/
theorem roots_le {q : ℕ} (hI : Fintype.card I = q) {KS w : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hS : KSOK q KS) (hw : RootOK q KS w) (p : I → Owner)
    {t t' : Owner} (ht : t.2 = t'.2) {c : ℕ} (hG : (clG p t).card = sA p t + sA p t' + c) (l : Leaf) {x u : ℕ} (hx : x + u ≤ (clG p t).card) :
    ∑ m ∈ univ.erase l, umean (I → Leaf) (gJ p t t' l m x u) ≤ w (sA p t) (sA p t') c x u := by
  have eG : clG p t' = clG p t := by unfold clG; rw [ht]
  have hq : (clG p t).card ≤ q := by rw [← hI]; exact card_le_univ _
  obtain ⟨w0, w1⟩ := hw (sA p t) (sA p t') c x u (by omega) (by omega)
  have b1 : sB p t = sA p t' + c := by have := card_G p t; omega
  have b2 : sB p t' = sA p t + c := by have := card_G p t'; rw [eG] at this; omega
  let i : Leaf → (I → Leaf) → ℚ := fun m r => if hc (clG p t) l r = x ∧ hc (clG p t) m r = u then 1 else 0
  have i0 : ∀ m r, 0 ≤ i m r := fun m r => by simp only [i]; split_ifs <;> norm_num
  have P : ∑ m ∈ univ.erase l, umean (I → Leaf) (fun r => i m r * pr p t l r ^ 2) ≤ ks7 KS (sA p t) (sA p t' + c) x u := by
    unfold ks7
    rw [← leaves l fun d => KS d (sA p t) (sA p t' + c) x u]
    refine sum_le_sum fun m hm => ?_
    have := pr_KS hI hS p t (ne_of_mem_erase hm).symm hx
    rw [b1] at this
    refine le_trans (le_of_eq (umean_congr fun r => ?_)) this
    simp only [i]; split_ifs <;> simp
  have P' : ∑ m ∈ univ.erase l, umean (I → Leaf) (fun r => i m r * pr p t' m r ^ 2) ≤ ks7 KS (sA p t') (sA p t + c) u x := by
    unfold ks7
    rw [← leaves l fun d => KS d (sA p t') (sA p t + c) u x]
    refine sum_le_sum fun m hm => ?_
    have := pr_KS hI hS p t' (ne_of_mem_erase hm) (x := u) (y := x) (by rw [eG]; omega)
    rw [b2, eG, dvl_comm m l] at this
    refine le_trans (le_of_eq (umean_congr fun r => ?_)) this
    simp only [i, and_comm]; split_ifs <;> simp
  refine abs_le_of_sq_le_sq' ?_ w0 |>.2
  have N0 : (0 : ℚ) ≤ (Fintype.card (I → Leaf) : ℚ) := by positivity
  have toS : ∀ f : Leaf → (I → Leaf) → ℚ, ∑ m ∈ univ.erase l, umean (I → Leaf) (f m) =
      ∑ z ∈ univ.erase l ×ˢ (univ : Finset (I → Leaf)), f z.1 z.2 / (Fintype.card (I → Leaf) : ℚ) := fun f => by
    rw [sum_product]; exact sum_congr rfl fun m _ => by unfold umean; rw [sum_div]
  have n0 : 0 ≤ ∑ m ∈ univ.erase l, umean (I → Leaf) (fun r => i m r * pr p t' m r ^ 2) :=
    sum_nonneg fun m _ => umean_nonneg fun r => mul_nonneg (i0 m r) (sq_nonneg _)
  have n1 : 0 ≤ ∑ m ∈ univ.erase l, umean (I → Leaf) (fun r => i m r * pr p t l r ^ 2) :=
    sum_nonneg fun m _ => umean_nonneg fun r => mul_nonneg (i0 m r) (sq_nonneg _)
  refine le_trans ?_ ((mul_le_mul P P' n0 (n1.trans P)).trans w1)
  rw [toS, toS fun m r => i m r * pr p t l r ^ 2, toS fun m r => i m r * pr p t' m r ^ 2]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => div_nonneg (mul_nonneg (i0 _ _) (sq_nonneg _)) N0)
    (fun z _ => div_nonneg (mul_nonneg (i0 _ _) (sq_nonneg _)) N0) fun z _ => le_of_eq ?_
  simp only [gJ, i]; split_ifs <;> ring

theorem pr_TJ {q : ℕ} (hI : Fintype.card I = q) {TJ : ℕ → ℕ → ℕ → ℕ → ℚ} (hJ : TJOK q TJ) (p : I → Owner)
    {t t' : Owner} (ht : t.2 = t'.2) (hne : t ≠ t') (l : Leaf) {x : ℕ} (hx : x ≤ (clG p t).card) :
    umean (I → Leaf) (fun r => if hc (clG p t) l r = x then pr p t l r * pr p t' l r else 0) ≤
      TJ (sA p t) (sA p t') ((clG p t).card - sA p t - sA p t') x := by
  let M' : Finset (clG p t) := univ.filter fun i => p i.val = t'
  have c : Fintype.card (clG p t) = (clG p t).card := Fintype.card_coe _
  have dM : Disjoint (ownM p t) M' := by
    rw [disjoint_left]; intro i; simp only [ownM, M', mem_filter, mem_univ, true_and]; intro h1 h2; exact hne (h1.symm.trans h2)
  have cM : M'.card = sA p t' := by
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; simpa [M', clA] using hi
    · intro a _ b _ h; exact Subtype.ext h
    · intro i hi
      have hi' : p i = t' := by simpa [clA] using hi
      exact ⟨⟨i, by simp [clG, hi', ht]⟩, by simpa [M'] using hi', rfl⟩
  have key := hJ (clG p t) (ownM p t) M' l x dM (by rw [c, ← hI]; exact card_le_univ _) (by rw [c]; exact hx)
  rw [c, card_ownM, cM] at key
  refine le_trans (le_of_eq ?_) key
  rw [← umean_restrict_finset (clG p t) (A := Leaf)]
  refine umean_congr fun r => ?_
  rw [pr_eq, card_in (clG p t) fun i => r i = l]
  have e : pr p t' l r = umean (M' → Wd) fun v => frZ M' l (fun i : clG p t => r i.val) v := by
    have eG : clG p t' = clG p t := by unfold clG; rw [ht]
    rw [pr_eq]
    unfold ownM
    have gen : ∀ (S : Finset I), S = clG p t → umean ((univ.filter fun i : S => p i.val = t' : Finset S) → Wd)
        (fun v => frZ (univ.filter fun i : S => p i.val = t') l (fun i : S => r i.val) v) =
        umean ((univ.filter fun i : clG p t => p i.val = t' : Finset (clG p t)) → Wd)
        (fun v => frZ (univ.filter fun i : clG p t => p i.val = t') l (fun i : clG p t => r i.val) v) := by
      rintro S rfl; rfl
    exact gen _ eG
  rw [e]
  rfl

/-- **Step M2.** Two targets with the same group and different owners, one middle round. -/
theorem m2_step {q : ℕ} (hI : Fintype.card I = q) {TJ : ℕ → ℕ → ℕ → ℕ → ℚ} {KS w : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hJ : TJOK q TJ) (hS : KSOK q KS)
    (hw : RootOK q KS w) {VX Y : Tab} (v0 : ∀ a b h, a + b + h ≤ q → 0 ≤ VX a b h) (hY : YOk q Y) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h') (m : MOK Φ VX) : M2OK (pairRound Φ) (m2V TJ w VX Y q) := by
  intro p t t' ht hne
  have eG : clG p t' = clG p t := by unfold clG; rw [ht]
  have eL : clL p t' = clL p t := by unfold clL; rw [ht]
  set G := clG p t with hGd
  set H := clL p t \ clG p t with hHd
  set O := (clL p t)ᶜ with hOd
  have dGH : Disjoint G H := disjoint_sdiff
  have dHO : Disjoint H O := disjoint_of_subset_left sdiff_subset disjoint_compl_right
  have dGO : Disjoint G O := disjoint_of_subset_left (clG_sub p t) disjoint_compl_right
  have dG : Disjoint G (H ∪ O) := disjoint_union_right.mpr ⟨dGH, dGO⟩
  have cH : H.card = sH p t := card_H p t
  have aa : sA p t + sA p t' ≤ G.card := by
    unfold sA
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (clA_sub p t) (eG ▸ clA_sub p t'))
    · rw [disjoint_left]; intro i; simp only [clA, mem_filter, mem_univ, true_and]; intro h1 h2; exact hne (h1.symm.trans h2)
  obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le aa
  have cc : G.card - sA p t - sA p t' = c := by omega
  have cL : (clL p t).card = G.card + H.card := by rw [cH, card_L, hGd, card_G]
  have cO : O.card = q - G.card - H.card := by rw [hOd, card_compl, hI, cL, Nat.sub_sub]
  have lL : G.card + H.card + O.card = q := by have := card_le_univ (clL p t); rw [hI] at this; omega
  rw [cc]
  unfold m2V
  rw [← hc', ← cH, ← cO]
  let V : Leaf → Leaf → ℚ := fun l m => umean (I → Leaf) fun r =>
    pr p t l r * pr p t' m r * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m)
  have e : pairRound Φ p t t' = umean Leaf fun l => ∑ m, V l m := by
    unfold pairRound
    calc _ = umean (I → Leaf) fun r => umean Leaf fun l => ∑ m : Leaf,
          pr p t l r * pr p t' m r * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m) := umean_congr fun r => by
          rw [umean_comm]
          refine umean_congr fun l => ?_
          rw [umean_sum]
          exact sum_congr rfl fun m _ => by rw [umean_mul_right, pr_pair p hne]
      _ = _ := by
          rw [umean_comm]; exact umean_congr fun l => umean_sum _ _
  rw [e]
  refine (umean_mono fun l => ?_).trans_eq (umean_const Leaf _)
  have pp : ∀ l m r, 0 ≤ pr p t l r * pr p t' m r := fun l m r => mul_nonneg (pr_nonneg _ _ _ _) (pr_nonneg _ _ _ _)
  have prD : ∀ m, Dep G (pr p t' m) := fun m => eG ▸ pr_dep p t' m
  rw [← add_sum_erase _ _ (mem_univ l)]
  refine add_le_add ?_ ?_
  · -- same leaf
    let g : ℕ → (I → Leaf) → ℚ := fun x r => if hc G l r = x then pr p t l r * pr p t' l r else 0
    have gD : ∀ x, Dep G (g x) := fun x r r' h => by simp only [g]; rw [hc_dep G l r r' h, pr_dep p t l r r' h, prD l r r' h]
    calc V l l ≤ umean (I → Leaf) fun r => ∑ x ∈ range (G.card + 1), g x r * VX x (hc H l r) (hc O l r) := by
          refine umean_mono fun r => ?_
          have es : shift t' l = shift t l := by unfold shift; rw [ht]
          have := m (fun i => shift (p i) (r i)) (shift t l)
          obtain ⟨a1, a2, a3, _⟩ := state p t l r
          rw [a1, a2, a3] at this
          rw [es, sum_eq_single (hc G l r)]
          · simp only [g, if_true]; exact mul_le_mul_of_nonneg_left this (pp l l r)
          · intro x _ h; simp [g, h.symm]
          · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le G l r))) h
      _ = ∑ x ∈ range (G.card + 1), umean (I → Leaf) (g x) * barK 1 VX x H.card O.card := by
          rw [umean_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [barK_one, ← mean_hc2 dHO l]
          exact indep (gD x) (fun r r' h => by
            show VX x _ _ = VX x _ _
            rw [hc_dep H l r r' fun i hi => h i (mem_union_left _ hi), hc_dep O l r r' fun i hi => h i (mem_union_right _ hi)]) dG
      _ ≤ _ := by
          refine sum_le_sum fun x hx => ?_
          have hx' := mem_range.mp hx
          have := pr_TJ hI hJ p ht hne l (x := x) (by rw [← hGd]; omega)
          rw [← hGd, cc] at this
          refine mul_le_mul_of_nonneg_right this ?_
          rw [barK_one]
          exact mb_nonneg fun j hj k hk => v0 _ _ _ (by omega)
  · -- different leaves
    let B : ℕ → ℚ := fun x => barK 1 Y x H.card O.card
    have B0 : ∀ x ≤ G.card, 0 ≤ B x := fun x hx => by
      simp only [B]; rw [barK_one]; exact mb_nonneg fun j hj k hk => hY.nn _ _ _ (by omega)
    have gD : ∀ m x u, Dep G (gJ p t t' l m x u) := fun m x u r r' h => by
      unfold gJ; rw [hc_dep (clG p t) l r r' h, hc_dep (clG p t) m r r' h, pr_dep p t l r r' h, prD m r r' h]
    have g0 : ∀ m x u r, 0 ≤ gJ p t t' l m x u r := fun m x u r => by unfold gJ; have := pp l m r; split_ifs <;> simp [this]
    have one : ∀ m ∈ univ.erase l, V l m ≤ ∑ x ∈ range (G.card + 1), ∑ u ∈ range (G.card - x + 1),
        umean (I → Leaf) (gJ p t t' l m x u) * (B x * B u) := fun m hm => by
      have hlm : l ≠ m := (ne_of_mem_erase hm).symm
      calc V l m ≤ umean (I → Leaf) fun r => ∑ x ∈ range (G.card + 1), ∑ u ∈ range (G.card - x + 1), gJ p t t' l m x u r *
            (ext2 Y x H.card O.card (hc H l r) (hc O l r) * ext2 Y u H.card O.card (hc H m r) (hc O m r)) := by
            refine umean_mono fun r => ?_
            have := d (fun i => shift (p i) (r i)) (shift t l) (shift t' m) hlm
            obtain ⟨a1, a2, a3, _⟩ := state p t l r
            obtain ⟨b1, b2, b3, _⟩ := state p t' m r
            rw [eG, eL] at b2; rw [eG] at b1; rw [eL] at b3
            simp only [a1, a2, a3, b1, b2, b3] at this
            have h2 := hc_two G hlm r
            rw [sum_eq_single (hc G l r), sum_eq_single (hc G m r)]
            · simp only [gJ, ext2, ← hGd, and_self, if_true]
              rw [min_eq_left (hc_le H l r), min_eq_left (hc_le O l r), min_eq_left (hc_le H m r), min_eq_left (hc_le O m r)]
              exact mul_le_mul_of_nonneg_left this (pp l m r)
            · intro u _ h; simp [gJ, ← hGd, h.symm]
            · intro h; exact absurd (mem_range.mpr (by omega)) h
            · intro x _ h; exact sum_eq_zero fun u _ => by simp [gJ, ← hGd, h.symm]
            · intro h; exact absurd (mem_range.mpr (by omega)) h
        _ ≤ _ := by
            rw [umean_sum]
            refine sum_le_sum fun x hx => ?_
            rw [umean_sum]
            refine sum_le_sum fun u hu => ?_
            have hx' := mem_range.mp hx
            have hu' := mem_range.mp hu
            rw [indep (gD m x u) (T := H ∪ O) (g := fun r => ext2 Y x H.card O.card (hc H l r) (hc O l r) * ext2 Y u H.card O.card (hc H m r) (hc O m r))
              (fun r r' h => by
                have h1 : ∀ i ∈ H, r i = r' i := fun i hi => h i (mem_union_left _ hi)
                have h2 : ∀ i ∈ O, r i = r' i := fun i hi => h i (mem_union_right _ hi)
                simp only [hc_dep H l r r' h1, hc_dep O l r r' h2, hc_dep H m r r' h1, hc_dep O m r r' h2]) dG]
            refine mul_le_mul_of_nonneg_left ?_ (umean_nonneg (g0 m x u))
            obtain ⟨_, x2, x3⟩ := ext2_mono hY (x := x) (H := H.card) (O := O.card) (by omega)
            obtain ⟨_, y2, y3⟩ := ext2_mono hY (x := u) (H := H.card) (O := O.card) (by omega)
            have := neg2 dHO hlm x2 x3 y2 y3
            rw [mb_ext2, mb_ext2] at this
            exact this
    refine (sum_le_sum one).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    rw [sum_comm]
    refine sum_le_sum fun u hu => ?_
    have hx' := mem_range.mp hx
    have hu' := mem_range.mp hu
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (roots_le hI hS hw p ht hc' l (by rw [← hGd]; omega)) (mul_nonneg (B0 x (by omega)) (B0 u (by omega)))

/-- The bound `Y Y'` from the two tables of step D0. -/
theorem d0_yy {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} {W G Y : Tab} (y0 : ∀ a b h, a + b + h ≤ q → 0 ≤ Y a b h)
    (hY : ∀ a b h, a + b + h ≤ q → W a b h ^ 2 + G a b h ^ 2 ≤ Y a b h ^ 2) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ (d0B K1 [W, G] [])) : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h' := by
  intro p t t' ht
  refine (d p t t' ht).trans ?_
  have lq : ∀ t, sA p t + sB p t + sH p t ≤ q := fun t => by rw [← card_L, ← hI]; exact card_le_univ _
  simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 := hY _ _ _ (lq t)
  have h2 := hY _ _ _ (lq t')
  refine le_of_sq_le_sq ?_ (mul_nonneg (y0 _ _ _ (lq t)) (y0 _ _ _ (lq t')))
  rw [mul_pow (Y _ _ _)]
  refine le_trans ?_ (mul_le_mul h1 h2 (by positivity) (by positivity))
  nlinarith [sq_nonneg (W (sA p t) (sB p t) (sH p t) * G (sA p t') (sB p t') (sH p t') - G (sA p t) (sB p t) (sH p t) * W (sA p t') (sB p t') (sH p t'))]
end P512S
