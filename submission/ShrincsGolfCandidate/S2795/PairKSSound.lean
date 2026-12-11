import ShrincsGolfCandidate.S2795.PairKSLaw
import ShrincsGolfCandidate.S2795.PairM2Def
import ShrincsGolfCandidate.S2795.PairKSProg

/-!
# The kernel check proves the second-moment law (`KSound.lean`)
-/
namespace P512S
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open Finset P512L P512D
open PD0
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab ac get_tab get_eq ac_eq fo_eq sumR)

theorem an8 (f : ℕ → ℕ) : an f (List.range 8) 0 = ∑ T ∈ range 8, f T := by rw [an_eq, sumR, zero_add]

/-! ### Own signatures -/
theorem gpt_wd {d a b c : ℕ} (hd : d < 3) (ha : a < 10) (hb : b < 10) (_hc : c < 8) : get 0 (gpt a b c) (5 + d) = wd d a b c := by
  unfold wd
  have h : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h with rfl | rfl | rfl
  · change cond (Nat.ble a 8) 0 (g3 TT 9 9 7) = _
    rw [cond_ble, TT_eq (by norm_num) (by norm_num) (by norm_num)]; simp; split_ifs <;> first | rfl | omega
  · change cond (Nat.ble b 8) 0 (g3 TT a 9 7) = _
    rw [cond_ble, TT_eq ha (by norm_num) (by norm_num)]; simp; split_ifs <;> first | rfl | omega
  · change cond (Nat.ble c 6) 0 (g3 TT a b 7) = _
    rw [cond_ble, TT_eq ha hb (by norm_num)]; simp; split_ifs <;> first | rfl | omega

theorem nu_gpt (x y z : ℕ) : nu (fun a b c => (gT a b c : ℤ)) x y z = ((get 0 (gpt x y z) 1 : ℕ) : ℤ) - ((get 0 (gpt x y z) 2 : ℕ) : ℤ) := by
  change _ = ((Nat.sub (dP TT x y z) (dN TT x y z) : ℕ) : ℤ) - ((Nat.sub (dN TT x y z) (dP TT x y z) : ℕ) : ℤ)
  have e1 : nu (fun a b c => (gT a b c : ℤ)) x y z = (dP TT x y z : ℤ) - dN TT x y z := by
    unfold dP dN nu
    simp only [gT_eq, Nat.add_eq, Nat.succ_eq_add_one]
    push_cast; ring
  rw [e1, Nat.sub_eq, Nat.sub_eq]; omega

theorem land_sub : ∀ T < 8, ∀ S < 8, Nat.land T S = T ↔ Sb T ⊆ Sb S := by decide +kernel

/-- The grid table. -/
noncomputable def LLg : List (List (List ℕ)) := tab 8 fun S => fil S gps

theorem sbs_eq {S : ℕ} (hS : S < 8) {t : ℕ} (ht : t = 1 ∨ t = 2) (i j k l : ℕ) :
    ((sbs (tab 8 fun T => mo (get [] LLg T) t i j k l) S : ℕ) : ℤ) = ∑ a ∈ range 10, ∑ b ∈ range 10, ∑ c ∈ range 8,
      if fl a b c ⊆ Sb S then ((get 0 (gpt a b c) t : ℕ) : ℤ) * ∏ u, (W4 a b c u : ℤ) ^ (![i, j, k, l] : Fin 4 → ℕ) u else 0 := by
  unfold sbs
  rw [an8]
  let f : List ℕ → ℕ := fun e => Nat.mul (get 0 e t)
    (Nat.mul (Nat.pow (get 0 e 5) i) (Nat.mul (Nat.pow (get 0 e 6) j) (Nat.mul (Nat.pow (get 0 e 7) k) (Nat.pow (get 0 e 3) l))))
  have h1 : ∀ T ∈ range 8, cond (Nat.beq (Nat.land T S) T) (get 0 (tab 8 fun T => mo (get [] LLg T) t i j k l) T) 0 =
      ∑ n ∈ range 800, if fc (n / 80) (n / 8 % 10) (n % 8) = T then (if Sb T ⊆ Sb S then f (gpt (n / 80) (n / 8 % 10) (n % 8)) else 0) else 0 := fun T hT => by
    rw [mem_range] at hT
    rw [cond_beq, get_tab _ _ hT]
    simp only [land_sub T hT S hS]
    unfold mo LLg
    rw [get_tab _ _ hT, an_eq, zero_add, fil_sum, gps_sum _ fun e e1 e2 => by rcases ht with rfl | rfl <;> simp [e1, e2]]
    split_ifs with h
    · rfl
    · simp
  rw [sum_congr rfl h1, sum_comm, Nat.cast_sum, ← sum800]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  obtain ⟨f1, f2⟩ := fc_eq (n / 80) (n / 8 % 10) (n % 8)
  rw [sum_ite_eq (range 8), if_pos (mem_range.mpr f1), f2]
  have ha : n / 80 < 10 := by omega
  have hb : n / 8 % 10 < 10 := by omega
  have hc : n % 8 < 8 := by omega
  generalize n / 80 = a at ha ⊢
  generalize n / 8 % 10 = b at hb ⊢
  generalize n % 8 = c at hc ⊢
  split_ifs
  · have w0 := gpt_wd (d := 0) (by norm_num) ha hb hc
    have w1 := gpt_wd (d := 1) (by norm_num) ha hb hc
    have w2 := gpt_wd (d := 2) (by norm_num) ha hb hc
    have w3 : get 0 (gpt a b c) 3 = Tc a b c := TT_eq ha hb hc
    simp only [f, Nat.mul_eq, Nat.pow_eq]
    rw [show get 0 (gpt a b c) 5 = _ from w0, show get 0 (gpt a b c) 6 = _ from w1, show get 0 (gpt a b c) 7 = _ from w2, w3, Fin.prod_univ_four]
    simp only [W4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  · rfl

theorem mq_eq {S : ℕ} (hS : S < 8) (i j k l : ℕ) : ((get 0 (mq LLg i j k l) S : ℕ) : ℤ) = cC (Sb S) ![i, j, k, l] ^ 2 := by
  unfold mq
  rw [fn1_eq, fn1_eq, get_tab _ _ hS, fn_eq, fn_eq]
  unfold P512D.sq
  rw [fn_eq]
  have e : cC (Sb S) ![i, j, k, l] = ((sbs (tab 8 fun T => mo (get [] LLg T) 1 i j k l) S : ℕ) : ℤ) -
      ((sbs (tab 8 fun T => mo (get [] LLg T) 2 i j k l) S : ℕ) : ℤ) := by
    rw [sbs_eq hS (Or.inl rfl), sbs_eq hS (Or.inr rfl), ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [nu_gpt]
    split_ifs <;> ring
  rw [e]
  generalize sbs (tab 8 fun T => mo (get [] LLg T) 1 i j k l) S = p
  generalize sbs (tab 8 fun T => mo (get [] LLg T) 2 i j k l) S = n
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  rcases le_total p n with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]; push_cast [Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]; push_cast [Nat.cast_sub h]; ring

theorem ch_eq : ∀ n < 8, ∀ k < 8, ch n k = n.choose k := by decide +kernel

theorem sum_tri {a : ℕ} (ha : a < 8) (g : ℕ → ℤ) (t : ℕ) (_ht : t ≤ a) : ∑ k ∈ range 8, (if t + k ≤ a then g k else 0) = ∑ k ∈ range (a - t + 1), g k := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k; simp only [mem_filter, mem_range]; omega

theorem sum512 (f : ℕ → ℕ → ℕ → ℤ) : ∑ i ∈ range 512, f (i / 64) (i / 8 % 8) (i % 8) =
    ∑ a ∈ range 8, ∑ b ∈ range 8, ∑ c ∈ range 8, f a b c := by
  simp_rw [← sum_product']
  refine sum_bij' (fun i _ => (i / 64, i / 8 % 8, i % 8)) (fun p _ => p.1 * 64 + p.2.1 * 8 + p.2.2) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_product, mem_range] at hi ⊢; omega
  · intro p hp; simp only [mem_product, mem_range] at hp ⊢; omega
  · intro i hi; simp only [mem_range] at hi ⊢; omega
  · rintro ⟨a, b, c⟩ hp
    simp only [mem_product, mem_range] at hp
    simp only [Prod.mk.injEq]; omega
  · intro i _; rfl

theorem rcs_sum (LL : List (List (List ℕ))) (a : ℕ) (f : List ℕ → ℕ) : ((rcs LL a).map f).sum =
    ∑ n ∈ range 512, if n / 64 + n / 8 % 8 + n % 8 ≤ a then f (rcd LL a (n / 64) (n / 8 % 8) (n % 8)) else 0 := by
  have key : ∀ L : List ℕ, ((fo (fun n r => fn (Nat.div n 64) fun i => fn (Nat.mod (Nat.div n 8) 8) fun j => fn (Nat.mod n 8) fun k =>
      cond (Nat.ble (Nat.add (Nat.add i j) k) a) (rcd LL a i j k :: r) r) [] L).map f).sum =
        (L.map fun n => if n / 64 + n / 8 % 8 + n % 8 ≤ a then f (rcd LL a (n / 64) (n / 8 % 8) (n % 8)) else 0).sum := fun L => by
    induction L with
    | nil => rfl
    | cons n L ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      refine (congrArg (fun r => (List.map f r).sum) ((fn_eq _ _).trans ((fn_eq _ _).trans ((fn_eq _ _).trans (cond_ble _ _ _ _))))).trans ?_
      simp only [Nat.add_eq]
      split_ifs with h h' h'
      · rw [List.map_cons, List.sum_cons]; rfl
      · exact absurd h h'
      · exact absurd h' h
      · rw [zero_add]; rfl
  exact (key _).trans (sumR _ _)

theorem cls_card : ∀ (l : Leaf) (j : Fin 4), (∑ x, if cls l x = j then 1 else 0 : ℕ) = ![4, 2, 1, 1] j := by decide +kernel
theorem cls_self (l : Leaf) : cls l l = 3 := if_pos rfl

theorem uc_eq {l m : Leaf} (h : l ≠ m) (Y V : ℤ) (j : Fin 4) : uc l (w2 l m Y V) j =
    (![4, 2, 1, 1] j : ℕ) + (if j = 3 then Y - 1 else 0) + if cls l m = j then V - 1 else 0 := by
  have e : ∀ x : Leaf, (if cls l x = j then w2 l m Y V x else 0) = ((if cls l x = j then 1 else 0 : ℕ) : ℤ) +
      (if x = l then (if j = 3 then Y - 1 else 0) else 0) + if x = m then (if cls l m = j then V - 1 else 0) else 0 := fun x => by
    unfold w2
    by_cases h1 : x = l
    · subst h1
      rw [cls_self]
      by_cases h2 : (3 : Fin 4) = j
      · subst h2; simp [h]
      · simp [h, h2, Ne.symm h2]
    · by_cases h2 : x = m
      · subst h2; by_cases h3 : cls l x = j <;> simp [h1, h3]
      · by_cases h3 : cls l x = j <;> simp [h1, h2, h3]
  unfold uc
  simp_rw [e]
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ l, if_pos (mem_univ l), sum_ite_eq' univ m, if_pos (mem_univ m), ← Nat.cast_sum, cls_card]

theorem uN_eq {l m : Leaf} (h : l ≠ m) {V : ℕ} (hV : 1 ≤ V) (Y : ℕ) (j : Fin 4) (hj : j.val < 3) :
    uc l (w2 l m Y V) j = (uN V (dvl l m) j.val : ℕ) := by
  rw [uc_eq h, if_neg fun h' => by rw [h'] at hj; exact absurd hj (by decide), add_zero]
  unfold uN
  rw [cond_beq, Nat.sub_eq, Nat.add_eq]
  have e := cls_ne l m h.symm
  have e2 : cls l m = j ↔ j.val = dvl l m := by rw [← e, Fin.ext_iff]; exact eq_comm
  simp only [e2]
  have e3 : ((![4, 2, 1, 1] : Fin 4 → ℕ) j) = get 0 [4, 2, 1] j.val := by
    fin_cases j <;> first | rfl | exact absurd hj (by decide)
  rw [e3]
  split_ifs
  · push_cast [Nat.cast_sub hV]; ring
  · simp
theorem uc3 {l m : Leaf} (h : l ≠ m) (Y V : ℤ) : uc l (w2 l m Y V) 3 = Y := by
  rw [uc_eq h, if_pos rfl, if_neg fun h' => ?_]
  · simp
  · have e := cls_ne l m h.symm
    have := (dvl_agree l m h).1
    rw [h'] at e
    have : (3 : Fin 4).val = 3 := rfl
    omega

theorem oq_eq {l m : Leaf} (h : l ≠ m) {V : ℕ} (hV : 1 ≤ V) (Y : ℕ) {S a : ℕ} (hS : S < 8) (ha : a < 8) :
    ((get 0 (get [] (oq (tab 8 fun a => rcs LLg a) V Y (dvl l m)) S) a : ℕ) : ℤ) = DW l (w2 l m Y V) a (Sb S) := by
  unfold oq
  rw [fn_eq, fn_eq, fn_eq, get_tab _ _ hS, get_tab _ _ ha, get_tab _ _ ha, an_eq, zero_add, rcs_sum]
  let g : ℕ → ℕ → ℕ → ℤ := fun i j k => ((a.choose i * (a - i).choose j * (a - i - j).choose k : ℕ) : ℤ) *
    (cC (Sb S) ![i, j, k, a - i - j - k] ^ 2 * (uc l (w2 l m Y V) 0 ^ i * (uc l (w2 l m Y V) 1 ^ j * (uc l (w2 l m Y V) 2 ^ k *
      uc l (w2 l m Y V) 3 ^ (a - i - j - k)))))
  rw [Nat.cast_sum]
  trans ∑ n ∈ range 512, (fun i j k => if i + j + k ≤ a then g i j k else 0) (n / 64) (n / 8 % 8) (n % 8)
  · refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    have hi : n / 64 < 8 := by omega
    have hj : n / 8 % 8 < 8 := by omega
    have hk : n % 8 < 8 := by omega
    generalize n / 64 = i at hi ⊢
    generalize n / 8 % 8 = j at hj ⊢
    generalize n % 8 = k at hk ⊢
    dsimp only
    split_ifs with hs
    · have q := mq_eq hS i j k (a - i - j - k)
      have q' : get 0 (rcd LLg a i j k) (Nat.add 5 S) = get 0 (mq LLg i j k (a - i - j - k)) S := by
        rw [Nat.add_eq, Nat.add_comm]; rfl
      have c : get 0 (rcd LLg a i j k) 4 = a.choose i * (a - i).choose j * (a - i - j).choose k := by
        change ch a i * ch (a - i) j * ch (a - i - j) k = _
        rw [ch_eq a ha i hi, ch_eq (a - i) (by omega) j hj, ch_eq (a - i - j) (by omega) k hk]
      rw [q', c, show get 0 (rcd LLg a i j k) 0 = i from rfl, show get 0 (rcd LLg a i j k) 1 = j from rfl,
        show get 0 (rcd LLg a i j k) 2 = k from rfl, show get 0 (rcd LLg a i j k) 3 = a - i - j - k from rfl]
      simp only [Nat.mul_eq, Nat.pow_eq, g]
      rw [uN_eq h hV Y 0 (by decide), uN_eq h hV Y 1 (by decide), uN_eq h hV Y 2 (by decide), uc3 h, ← q]
      push_cast; rfl
    · rfl
  rw [sum512 fun i j k => if i + j + k ≤ a then g i j k else 0]
  unfold DW
  have e1 : ∀ i ∈ range 8, ∑ j ∈ range 8, ∑ k ∈ range 8, (if i + j + k ≤ a then g i j k else 0) =
      if 0 + i ≤ a then ∑ j ∈ range (a - i + 1), ∑ k ∈ range (a - i - j + 1), g i j k else 0 := fun i _ => by
    rw [zero_add]
    split_ifs with hi
    · rw [← sum_tri ha _ i hi]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [sum_tri ha _ (i + j) hj, Nat.sub_sub]
      · exact sum_eq_zero fun k _ => if_neg (by omega)
    · exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => if_neg (by omega)
  rw [sum_congr rfl e1, sum_tri ha _ 0 (Nat.zero_le _), Nat.sub_zero]

/-! ### Other signatures -/
theorem sps_chk : ∀ S < 8, ∀ T < 8, (Nat.land S T = S ↔ Sb S ⊆ Sb T) ∧ (Nat.land S T = S →
    (get 0 [0, 1, 1, 0, 1, 0, 0, 1] (Nat.sub T S) = 0 ∧ (-1 : ℤ) ^ (Sb T \ Sb S).card = 1) ∨
    (get 0 [0, 1, 1, 0, 1, 0, 0, 1] (Nat.sub T S) = 1 ∧ (-1 : ℤ) ^ (Sb T \ Sb S).card = -1)) := by
  simp only [get_eq]
  decide +kernel
theorem Sb_univ : (univ : Finset (Finset (Fin 3))) = (range 8).image Sb := by decide +kernel
theorem Sb_inj : ∀ S < 8, ∀ T < 8, Sb S = Sb T → S = T := by decide +kernel
theorem sum_Sb (f : Finset (Fin 3) → ℤ) : ∑ S, f S = ∑ S ∈ range 8, f (Sb S) := by
  rw [Sb_univ, sum_image fun S hS T hT h => Sb_inj S (mem_range.mp hS) T (mem_range.mp hT) h]

theorem exN_eq {l m : Leaf} (h : l ≠ m) {S : ℕ} (hS : S < 8) (V Y q b : ℕ) (hb : b ≤ q) :
    ((get 0 (get [] (exN (fr (pwr V Y q) q (dvl l m)) q) b) S : ℕ) : ℤ) = EW l (w2 l m Y V) b (Sb S) := by
  classical
  have h0 : 0 ≤ EW l (w2 l m Y V) b (Sb S) := by
    have e := foreignE (F := Fin b) l (Sb S) (w2 l m Y V)
    rw [Fintype.card_fin] at e
    rw [← e]
    refine sum_nonneg fun r _ => mul_nonneg ?_ (by rw [w2_prod]; positivity)
    split_ifs <;> norm_num
  have e : EW l (w2 l m Y V) b (Sb S) = ((sps (get [] (fr (pwr V Y q) q (dvl l m)) b) S 0 : ℕ) : ℤ) -
      ((sps (get [] (fr (pwr V Y q) q (dvl l m)) b) S 1 : ℕ) : ℤ) := by
    unfold EW sps
    rw [an8, an8, sum_Sb, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun T hT => ?_
    have hT := mem_range.mp hT
    obtain ⟨c1, c2⟩ := sps_chk S hS T hT
    rw [cond_beq, cond_beq, cond_beq, cond_beq, foreign2 h, ← fr_eq h hT V Y q b hb]
    by_cases hl : Nat.land S T = S
    · rw [if_pos (c1.mp hl), if_pos hl, if_pos hl]
      rcases c2 hl with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2] <;> simp
    · rw [if_neg fun h' => hl (c1.mpr h'), if_neg hl, if_neg hl]; simp
  unfold exN
  rw [get_tab _ _ (Nat.lt_succ_of_le hb), fn1_eq, get_tab _ _ hS, Nat.sub_eq]
  omega

/-- The packed second moments. -/
noncomputable def zK (V Y q d a b : ℕ) : ℕ := zp (oq (tab 8 fun a => rcs LLg a) V Y d) (exN (fr (pwr V Y q) q d) q) a b

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The program computes the sum of the squares. -/
theorem zK_eq {V : ℕ} (hV : 1 ≤ V) (Y : ℕ) {q s : ℕ} (M : Finset Z) {l m : Leaf} (h : l ≠ m) (hs : Fintype.card Z = s) (hM : M.card < 8)
    (hq : s ≤ q) : zK V Y q (dvl l m) M.card (s - M.card) = ∑ r : Z → Leaf, (∑ v : M → Wd, tw M l r v) ^ 2 *
      (Y ^ (univ.filter fun i => r i = l).card * V ^ (univ.filter fun i => r i = m).card) := by
  have h' := countQ M l (w2 l m Y V)
  simp only [w2_prod, hs] at h'
  zify
  rw [h', sum_Sb]
  unfold zK zp
  rw [ac_eq, sumR, zero_add, Nat.cast_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_range] at hS
  rw [Nat.mul_eq, Nat.cast_mul, oq_eq h hV Y hS hM, exN_eq h hS V Y q _ (by omega)]

theorem cksq_spec {W d s : ℕ} {A F R : List (List ℕ)} (h : cksq (2 ^ W) ((2 ^ W) ^ 32) d A F s R = true) {x y : ℕ} (hxy : x + y ≤ s) :
    (∀ a < 8, a ≤ s → a + x ≠ 0 → slot W (zp A F a (s - a)) (32 * x + y) * 2 ^ 40 ≤
      (47 ^ (a + 1)) ^ 2 * 8 ^ s * (get 0 (get [] R x) y / (2 ^ 128) ^ (3 * (min s 8 - a) + d) % 2 ^ 128)) ∧
    (8 ≤ s → slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ s) (32 * x + y) * 2 ^ 40 ≤ 8 ^ s * (get 0 (get [] R x) y / (2 ^ 128) ^ d % 2 ^ 128)) := by
  unfold cksq at h
  rw [fn_eq] at h
  have h' := (Bool.cond_false_right _ _).symm.trans h
  obtain ⟨h2, h1⟩ := (Bool.and_eq_true _ _).mp h'
  refine ⟨fun a ha has hax => ?_, fun h8 => ?_⟩
  · have h3 := al_iff h2 a ha
    rw [cond_ble, if_pos has, fn_eq, fn_eq, fn_eq, fn_eq, cond_ble] at h3
    have h4 := ckz_spec h3 hxy hax
    simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.pow_eq, Nat.succ_eq_add_one, ← Nat.min_def] at h4
    exact h4
  · rw [cond_ble, if_pos h8, fn_eq] at h1
    have h4 := ckz_spec h1 hxy (by omega)
    simp only [Nat.add_eq, Nat.pow_eq] at h4
    exact h4

theorem RCS_eq : RCS = tab 8 fun a => rcs LLg a := by
  unfold RCS
  rw [fn2_eq, fn3_eq]; rfl

/-- What the check says. -/
theorem ksC_spec {W q d : ℕ} {K : List (List (List ℕ))} (h : ksC W q d K = true) {s x y : ℕ} (hs : s ≤ q) (hxy : x + y ≤ s) :
    (∀ a < 8, a ≤ s → a + x ≠ 0 → slot W (zK (2 ^ W) ((2 ^ W) ^ 32) q d a (s - a)) (32 * x + y) * 2 ^ 40 ≤
      (47 ^ (a + 1)) ^ 2 * 8 ^ s * (at3' K s x y / (2 ^ 128) ^ (3 * (min s 8 - a) + d) % 2 ^ 128)) ∧
    (8 ≤ s → slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ s) (32 * x + y) * 2 ^ 40 ≤ 8 ^ s * (at3' K s x y / (2 ^ 128) ^ d % 2 ^ 128)) := by
  unfold ksC at h
  rw [fn_eq, fn_eq, fn3_eq, RCS_eq, fn2_eq, fn2_eq, fn2_eq, fn2_eq] at h
  have h1 := al_iff h s (Nat.lt_succ_of_le hs)
  rw [fn2_eq] at h1
  exact cksq_spec h1 hxy

/-- **The second-moment law holds for the literal `K`** if the three closed checks pass. -/
theorem ks_ok {W q : ℕ} {K : List (List (List ℕ))} (hq : q < 32) (hW : 8 ^ q * (47 ^ 8) ^ 2 < 2 ^ W) (hc : ∀ d < 3, ksC W q d K = true) :
    KSOK q (kdQ K) := by
  intro Z _ _ M l m x y hlm hZ hxy
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card Z = s := ⟨_, rfl⟩
  rw [hs] at hZ hxy ⊢
  have hMs : M.card ≤ s := hs ▸ card_le_univ M
  obtain ⟨c1, c2⟩ := ksC_spec (hc _ (dvl_agree l m hlm).1) hZ hxy
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hs]
  have cW : Fintype.card (M → Wd) = 47 ^ M.card := by rw [Fintype.card_fun, card_wd, Fintype.card_coe]
  have hH : ∀ r : Z → Leaf, (univ.filter fun i => r i = l).card + (univ.filter fun i => r i = m).card ≤ s := fun r => hs ▸ hits_le r hlm
  have m0 : ∀ r : Z → Leaf, 0 ≤ umean (M → Wd) fun v => frZ M l r v := fun r => by
    unfold umean; exact div_nonneg (sum_nonneg fun v _ => frZ_nonneg M l r v) (Nat.cast_nonneg _)
  unfold kdQ
  rw [Nat.add_sub_cancel' hMs, le_div_iff₀ (by positivity)]
  rcases Nat.lt_or_ge M.card 8 with ha | ha
  · rw [min_eq_left ha.le]
    by_cases hax : M.card + x = 0
    · refine le_trans (le_of_eq ?_) (Nat.cast_nonneg _)
      rw [mul_eq_zero]; left
      rw [umean, sum_eq_zero fun r _ => ?_, zero_div]
      split_ifs with h
      · rw [umean, sum_eq_zero fun v _ => ?_, zero_div, zero_pow two_ne_zero]
        refine frZ_zero M l r v ?_
        rintro (h' | ⟨i, hi⟩)
        · have := card_pos.mpr h'; omega
        · have : 0 < (univ.filter fun i => r i = l).card := card_pos.mpr ⟨i, by simpa using hi⟩
          omega
      · rfl
    have spec := c1 _ ha hMs hax
    have tws : ∀ r : Z → Leaf, ∑ v : M → Wd, tw M l r v ≤ 47 ^ 8 := fun r => by
      refine (sum_le_sum fun v _ => (Tc_le _ _ _ : tw M l r v ≤ 47)).trans ?_
      rw [sum_const, card_univ, cW, smul_eq_mul, ← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [zK_eq Nat.one_le_two_pow _ M hlm hs ha hZ,
      slot2 (fun r : Z → Leaf => (∑ v : M → Wd, tw M l r v) ^ 2) (fun r => (univ.filter fun i => r i = l).card)
        (fun r => (univ.filter fun i => r i = m).card) (lt_of_le_of_lt hZ hq) hH ?_ hxy] at spec
    swap
    · refine lt_of_le_of_lt ((sum_le_sum fun r _ => Nat.pow_le_pow_left (tws r) 2).trans ?_) hW
      rw [sum_const, card_univ, cL, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hZ)
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    push_cast at spec'
    have main : (umean (Z → Leaf) fun r => if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then
        (umean (M → Wd) fun v => frZ M l r v) ^ 2 else 0) * ((47 ^ (M.card + 1)) ^ 2 * 8 ^ s) ≤
        ∑ r : Z → Leaf, if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then
          (∑ v : M → Wd, (tw M l r v : ℚ)) ^ 2 else 0 := by
      rw [umean, cL]
      push_cast
      rw [mul_comm (((47 : ℚ) ^ (M.card + 1)) ^ 2), ← mul_assoc, div_mul_cancel₀ _ (by positivity), sum_mul]
      refine sum_le_sum fun r _ => ?_
      split_ifs
      · rw [← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg (m0 r) (by positivity)) ?_ 2
        unfold umean
        rw [cW, pow_succ, ← mul_assoc]
        push_cast
        rw [div_mul_cancel₀ _ (by positivity), sum_mul]
        exact sum_le_sum fun v _ => (le_div_iff₀ (by norm_num)).mp (frZ_le_tw M l r v)
      · rw [zero_mul]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < (47 ^ (M.card + 1)) ^ 2 * 8 ^ s)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right main (by positivity : (0 : ℚ) ≤ 2 ^ 40)).trans ?_)
    · exact le_of_eq (by ring)
    · push_cast
      exact spec'
  · have h8 : 8 ≤ s := ha.trans hMs
    rw [min_eq_right ha, min_eq_right h8, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    have spec := c2 h8
    have gf : ((2 ^ W) ^ 32 + 2 ^ W + 6) ^ s = ∑ r : Z → Leaf, 1 * (((2 ^ W) ^ 32) ^ (univ.filter fun i => r i = l).card *
        (2 ^ W) ^ (univ.filter fun i => r i = m).card) := by
      have e1 := sum_fn (F := Z) (w2 l m ((2 ^ W) ^ 32) (2 ^ W))
      have e2 := sumA ∅ hlm (notMem_empty l) ((2 ^ W) ^ 32) (2 ^ W)
      simp only [notMem_empty, if_false, card_empty] at e2
      simp only [w2_prod] at e1
      rw [e2, hs] at e1
      zify
      simp only [one_mul]
      rw [e1]; push_cast; ring
    rw [gf, slot2 (fun _ : Z → Leaf => 1) (fun r => (univ.filter fun i => r i = l).card) (fun r => (univ.filter fun i => r i = m).card)
      (lt_of_le_of_lt hZ hq) hH ?_ hxy] at spec
    swap
    · rw [sum_const, card_univ, cL, smul_eq_mul, mul_one]
      refine lt_of_le_of_lt ?_ hW
      exact (Nat.pow_le_pow_right (by norm_num) hZ).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    push_cast at spec'
    have main : (umean (Z → Leaf) fun r => if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then
        (umean (M → Wd) fun v => frZ M l r v) ^ 2 else 0) * 8 ^ s ≤
        ∑ r : Z → Leaf, if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then (1 : ℚ) else 0 := by
      rw [umean, cL]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity)]
      refine sum_le_sum fun r _ => ?_
      split_ifs
      · exact pow_le_one₀ (m0 r) ((ShrincsGolfCandidate.M167_2832.OccFirewall.umean_mono fun v => frZ_le_one M l r v).trans_eq
          (ShrincsGolfCandidate.M167_2832.OccFirewall.umean_const _ 1))
      · exact le_rfl
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 8 ^ s)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right main (by positivity : (0 : ℚ) ≤ 2 ^ 40)).trans ?_)
    · exact le_of_eq (by ring)
    · push_cast
      exact spec'
end
end P512S
