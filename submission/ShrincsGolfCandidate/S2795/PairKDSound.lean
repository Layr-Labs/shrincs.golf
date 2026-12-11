import ShrincsGolfCandidate.S2795.PairKDLaw
import ShrincsGolfCandidate.S2795.PairKDProg
import ShrincsGolfCandidate.S2795.PairLaw4
import ShrincsGolfCandidate.S2795.PairD0Sound

/-!
# The kernel check proves the two-leaf law (`DSound.lean`)
-/
namespace P512S
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open Finset P512L P512D
open PD0
open ShrincsGolfCandidate.M167_2832.SplitPack (pack)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab ac get_tab get_eq ac_eq fo_eq sumR)

theorem an_eq {α : Type} (f : α → ℕ) (l : List α) (s : ℕ) : an f l s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    refine (fn_eq _ _).trans ((ih _).trans ?_)
    rw [List.map_cons, List.sum_cons, Nat.add_eq, add_assoc]

/-! ### Other signatures -/

theorem cfD_chk : ∀ d < 3, ∀ S < 8, ∀ j < 7,
    (∑ Q ∈ (Sb S).powerset, (-1) ^ Q.card * (if (∃ e ∈ Q, e.val = d) then (((nQ Q - 1).choose j : ℤ) * (-1) ^ j) else (((nQ Q).choose j : ℤ) * (-1) ^ j)) : ℤ) =
      (((DP.getD d []).getD S []).getD j 0 : ℤ) - (((DN.getD d []).getD S []).getD j 0 : ℤ) ∧
    (∑ Q ∈ (Sb S).powerset, (-1) ^ Q.card * (if (∃ e ∈ Q, e.val = d) then - (((nQ Q - 1).choose j : ℤ) * (-1) ^ j) else 0) : ℤ) =
      (((DP.getD d []).getD S []).getD (7 + j) 0 : ℤ) - (((DN.getD d []).getD S []).getD (7 + j) 0 : ℤ) := by decide +kernel

theorem dC_eq (V Y q b : ℕ) (hb : b ≤ q) (C : List ℕ) : (dC (get [] (pwr V Y q) b) C : ℤ) =
    ∑ j ∈ range 7, ((C.getD j 0 : ℤ) * ((Y : ℤ) + V + 6 - j) ^ b + (C.getD (7 + j) 0 : ℤ) * ((Y : ℤ) + 6 - j) ^ b) := by
  unfold dC pwr
  rw [an_eq, sumR, zero_add, get_tab _ _ (Nat.lt_succ_of_le hb), sum_range_add (n := 7) (m := 7) _, sum_add_distrib]
  push_cast
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [get_tab _ _ (by omega), get_eq]
    unfold bs
    rw [cond_ble, if_pos (by omega)]
    simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq, Nat.sub_eq]
    push_cast [Nat.cast_sub (show j ≤ 6 by omega)]
    ring
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [get_tab _ _ (by omega), get_eq]
    unfold bs
    rw [cond_ble, if_neg (by omega)]
    simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq, Nat.sub_eq]
    push_cast [Nat.cast_sub (show 7 + j ≤ 13 by omega)]
    ring

theorem F2_eq {d S : ℕ} (hd : d < 3) (hS : S < 8) (V Y q b : ℕ) (hb : b ≤ q) : F2 d (Sb S) b Y V =
    (dC (get [] (pwr V Y q) b) (get [] (get [] DP d) S) : ℤ) - dC (get [] (pwr V Y q) b) (get [] (get [] DN d) S) := by
  rw [dC_eq V Y q b hb, dC_eq V Y q b hb, ← sum_sub_distrib]
  unfold F2
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := cfD_chk d hd S hS j (mem_range.mp hj)
  simp only [get_eq]
  trans (((DP.getD d []).getD S []).getD j 0 - ((DN.getD d []).getD S []).getD j 0 : ℤ) * ((Y : ℤ) + V + 6 - j) ^ b +
    (((DP.getD d []).getD S []).getD (7 + j) 0 - ((DN.getD d []).getD S []).getD (7 + j) 0 : ℤ) * ((Y : ℤ) + 6 - j) ^ b
  · rw [← h1, ← h2, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun Q _ => ?_
    split_ifs <;> ring
  · ring

theorem fr_eq {l m : Leaf} (h : l ≠ m) {S : ℕ} (hS : S < 8) (V Y q b : ℕ) (hb : b ≤ q) :
    ((get 0 (get [] (fr (pwr V Y q) q (dvl l m)) b) S : ℕ) : ℤ) = F2 (dvl l m) (Sb S) b Y V := by
  have h0 : 0 ≤ F2 (dvl l m) (Sb S) b Y V := by
    have e := foreignW (F := Fin b) l (Sb S) (w2 l m Y V)
    rw [Fintype.card_fin, foreign2 h] at e
    rw [← e]
    refine sum_nonneg fun r _ => mul_nonneg ?_ (by rw [w2_prod]; positivity)
    unfold ind; split_ifs <;> norm_num
  have e := F2_eq (dvl_agree l m h).1 hS V Y q b hb
  unfold fr
  rw [get_tab _ _ (Nat.lt_succ_of_le hb), get_tab _ _ hS, Nat.sub_eq]
  omega

/-! ### Grid points -/

theorem gps_sum (f : List ℕ → ℕ) (hf : ∀ e, get 0 e 1 = 0 → get 0 e 2 = 0 → f e = 0) :
    (gps.map f).sum = ∑ k ∈ range 800, f (gpt (k / 80) (k / 8 % 10) (k % 8)) := by
  have key : ∀ l : List ℕ, ((fo (fun i r => fn1 (gpt (Nat.div i 80) (Nat.mod (Nat.div i 8) 10) (Nat.mod i 8)) fun e =>
      cond (Nat.beq (Nat.add (get 0 e 1) (get 0 e 2)) 0) r (e :: r)) [] l).map f).sum =
        (l.map fun k => f (gpt (k / 80) (k / 8 % 10) (k % 8))).sum := fun l => by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      refine (congrArg (fun r => (List.map f r).sum) ((fn1_eq _ _).trans (cond_beq _ _ _ _))).trans ?_
      simp only [Nat.add_eq]
      split_ifs with h
      · have h' := Nat.add_eq_zero_iff.mp h
        rw [show f (gpt (i / 80) (i / 8 % 10) (i % 8)) = 0 from hf _ h'.1 h'.2, zero_add]; rfl
      · rw [List.map_cons, List.sum_cons]; rfl
  exact (key _).trans (sumR _ _)

theorem wt_eq {V : ℕ} (hV : 1 ≤ V) (Y : ℕ) {d a b c : ℕ} (hd : d < 3) (ha : a < 10) (hb : b < 10) (hc : c < 8) :
    (wtE V Y d (gpt a b c) : ℤ) = Tc a b c * Y + pbn a b c + wd d a b c * (V - 1) := by
  have e : get 0 (gpt a b c) (Nat.add 5 d) = wd d a b c := by
    unfold wd
    have h : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases h with rfl | rfl | rfl
    · change cond (Nat.ble a 8) 0 (g3 TT 9 9 7) = _
      rw [cond_ble, TT_eq (by norm_num) (by norm_num) (by norm_num)]; simp; split_ifs <;> first | rfl | omega
    · change cond (Nat.ble b 8) 0 (g3 TT a 9 7) = _
      rw [cond_ble, TT_eq ha (by norm_num) (by norm_num)]; simp; split_ifs <;> first | rfl | omega
    · change cond (Nat.ble c 6) 0 (g3 TT a b 7) = _
      rw [cond_ble, TT_eq ha hb (by norm_num)]; simp; split_ifs <;> first | rfl | omega
  unfold wtE
  rw [e, show get 0 (gpt a b c) 3 = g3 TT a b c from rfl, show get 0 (gpt a b c) 4 = pb a b c from rfl, TT_eq ha hb hc, pb_eq ha hb hc]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  push_cast [Nat.cast_sub hV]; ring

/-- The covered words as a function on all of `ℕ`. -/
def gT (a b c : ℕ) : ℕ := if a < 10 ∧ b < 10 ∧ c < 8 then Tc a b c else 0
theorem gT_eq (a b c : ℕ) : g3 TT a b c = gT a b c := by
  unfold gT
  split_ifs with h
  · exact TT_eq h.1 h.2.1 h.2.2
  · unfold g3
    by_cases ha : a < 10
    · have h1 := TT_shape.2 _ (get_mem [] TT (TT_shape.1.symm ▸ ha))
      by_cases hb : b < 10
      · have h2 := h1.2 _ (get_mem [] _ (h1.1.symm ▸ hb))
        exact get_out _ _ (by rw [h2]; by_contra hc; exact h ⟨ha, hb, by omega⟩)
      · rw [get_out [] (get [] TT a) (by rw [h1.1]; omega)]; rfl
    · rw [get_out [] TT (by rw [TT_shape.1]; omega)]; rfl

theorem zpD_eq {V : ℕ} (hV : 1 ≤ V) (Y : ℕ) {l m : Leaf} (h : l ≠ m) {q a b i : ℕ} (ha : a < 8) (hb : b ≤ q) (hi : i = 1 ∨ i = 2) :
    (zp (ow (tab 8 fun S => fil S gps) V Y (dvl l m) i) (fr (pwr V Y q) q (dvl l m)) a b : ℤ) =
      ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ z ∈ range 8, ((get 0 (gpt x y z) i : ℕ) : ℤ) *
        ((Tc x y z * Y + pbn x y z + wd (dvl l m) x y z * (V - 1)) ^ a * F2 (dvl l m) (fl x y z) b Y V) := by
  unfold zp
  rw [ac_eq, sumR, zero_add]
  have h1 : ∀ S ∈ range 8, ((Nat.mul (get 0 (get [] (ow (tab 8 fun S => fil S gps) V Y (dvl l m) i) S) a)
      (get 0 (get [] (fr (pwr V Y q) q (dvl l m)) b) S) : ℕ) : ℤ) =
      ∑ k ∈ range 800, if fc (k / 80) (k / 8 % 10) (k % 8) = S then
        ((get 0 (gpt (k / 80) (k / 8 % 10) (k % 8)) i : ℕ) : ℤ) * ((wtE V Y (dvl l m) (gpt (k / 80) (k / 8 % 10) (k % 8)) : ℕ) : ℤ) ^ a *
          F2 (dvl l m) (Sb S) b Y V else 0 := fun S hS => by
    rw [mem_range] at hS
    rw [Nat.mul_eq, Nat.cast_mul, fr_eq h hS V Y q b hb]
    unfold ow
    rw [get_tab _ _ hS, get_tab _ _ ha, get_tab _ _ hS, an_eq, zero_add, fil_sum, gps_sum _ fun e e1 e2 => by
      rcases hi with rfl | rfl <;> simp [e1, e2], Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have e0 : get 0 (gpt (k / 80) (k / 8 % 10) (k % 8)) 0 = fc (k / 80) (k / 8 % 10) (k % 8) := rfl
    simp only [e0]
    split_ifs
    · simp only [Nat.mul_eq, Nat.pow_eq]; push_cast; ring
    · simp
  rw [Nat.cast_sum, sum_congr rfl h1, sum_comm, ← sum800]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  obtain ⟨f1, f2⟩ := fc_eq (k / 80) (k / 8 % 10) (k % 8)
  rw [sum_ite_eq (range 8), if_pos (mem_range.mpr f1), f2, wt_eq hV Y (dvl_agree l m h).1 (by omega) (by omega) (by omega)]
  ring

/-- The packed outcomes. -/
noncomputable def zD (V Y q d a b : ℕ) : ℕ :=
  Nat.sub (zp (ow (tab 8 fun S => fil S gps) V Y d 1) (fr (pwr V Y q) q d) a b) (zp (ow (tab 8 fun S => fil S gps) V Y d 2) (fr (pwr V Y q) q d) a b)

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The program computes the sum over all outcomes. -/
theorem zD_eq {V : ℕ} (hV : 1 ≤ V) (Y : ℕ) {q s : ℕ} (M : Finset Z) {l m : Leaf} (h : l ≠ m) (hs : Fintype.card Z = s) (hM : M.card < 8)
    (hq : s ≤ q) : zD V Y q (dvl l m) M.card (s - M.card) = ∑ r : Z → Leaf, ∑ v : M → Wd, tw M l r v *
      (Y ^ (univ.filter fun i => r i = l).card * V ^ (univ.filter fun i => r i = m).card) := by
  have h' := count2 M h Y V (fun a b c => (gT a b c : ℤ)) (fun b c => by simp [gT]) (fun a c => by simp [gT]) fun a b => by simp [gT]
  have c0 : ∀ r v, tau M l r v 0 ≤ 9 := fun r v => tau_cap M l r v 0
  have c1 : ∀ r v, tau M l r v 1 ≤ 9 := fun r v => tau_cap M l r v 1
  have c2 : ∀ r v, tau M l r v 2 ≤ 7 := fun r v => tau_cap M l r v 2
  have e : ∀ r v, gT (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) = tw M l r v := fun r v =>
    if_pos ⟨Nat.lt_succ_of_le (c0 r v), Nat.lt_succ_of_le (c1 r v), Nat.lt_succ_of_le (c2 r v)⟩
  simp only [e] at h'
  have hb : s - M.card ≤ q := by omega
  have p1 := zpD_eq hV Y h (i := 1) hM hb (Or.inl rfl)
  have p2 := zpD_eq hV Y h (i := 2) hM hb (Or.inr rfl)
  have d : ∀ x y z, nu (fun a b c => (gT a b c : ℤ)) x y z = ((get 0 (gpt x y z) 1 : ℕ) : ℤ) - ((get 0 (gpt x y z) 2 : ℕ) : ℤ) := fun x y z => by
    change _ = ((Nat.sub (dP TT x y z) (dN TT x y z) : ℕ) : ℤ) - ((Nat.sub (dN TT x y z) (dP TT x y z) : ℕ) : ℤ)
    have e1 : nu (fun a b c => (gT a b c : ℤ)) x y z = (dP TT x y z : ℤ) - dN TT x y z := by
      unfold dP dN nu
      simp only [gT_eq, Nat.add_eq, Nat.succ_eq_add_one]
      push_cast; ring
    rw [e1, Nat.sub_eq, Nat.sub_eq]; omega
  simp only [d, sub_mul, sum_sub_distrib, hs] at h'
  rw [← p1, ← p2] at h'
  have h2 : ((∑ r : Z → Leaf, ∑ v : M → Wd, tw M l r v *
      (Y ^ (univ.filter fun i => r i = l).card * V ^ (univ.filter fun i => r i = m).card) : ℕ) : ℤ) = _ := Eq.trans (by push_cast; rfl) h'
  unfold zD
  rw [Nat.sub_eq]
  omega

/-- Slot `32 x + y` of a packed sum over outcomes. -/
theorem slot2 {Ω : Type} [Fintype Ω] (f H H' : Ω → ℕ) {W s x y : ℕ} (hs : s < 32) (hH : ∀ o, H o + H' o ≤ s) (hf : ∑ o, f o < 2 ^ W)
    (hxy : x + y ≤ s) : slot W (∑ o, f o * (((2 ^ W) ^ 32) ^ H o * (2 ^ W) ^ H' o)) (32 * x + y) = ∑ o, if H o = x ∧ H' o = y then f o else 0 := by
  have e : ∑ o, f o * (((2 ^ W) ^ 32) ^ H o * (2 ^ W) ^ H' o) = pack W (32 * (s + 1)) fun i => ∑ o, if 32 * H o + H' o = i then f o else 0 := by
    unfold pack
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    have := hH o
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_range.mpr (by omega)), pow_add, pow_mul]
  rw [e, slot_pack (fun i _ => lt_of_le_of_lt (sum_le_sum fun o _ => by split_ifs <;> simp) hf) (by omega)]
  refine sum_congr rfl fun o _ => if_congr ?_ rfl rfl
  have := hH o
  omega

theorem ckz_spec {W s a i D z : ℕ} {R : List (List ℕ)} (h : ckz (2 ^ W) ((2 ^ W) ^ 32) s a i D z R = true) {x y : ℕ} (hxy : x + y ≤ s)
    (hax : a + x ≠ 0) : slot W z (32 * x + y) * 2 ^ 40 ≤ D * (get 0 (get [] R x) y / (2 ^ 128) ^ i % 2 ^ 128) := by
  unfold ckz at h
  simp only [fn_eq] at h
  have h2 := al_iff h x (Nat.lt_succ_of_le (by omega))
  rw [cond_beq, if_neg (show ¬ Nat.add a x = 0 from hax)] at h2
  have h3 := Nat.le_of_ble_eq_true (al_iff h2 y (Nat.lt_succ_of_le (by rw [Nat.sub_eq]; omega)))
  have e1 : slot W z (32 * x + y) = z / ((2 ^ W) ^ 32) ^ x / (2 ^ W) ^ y % 2 ^ W := by
    unfold slot; rw [pow_add, pow_mul, Nat.div_div_eq_div_mul]
  rw [e1]
  exact h3

theorem cks_spec {W d s : ℕ} {AP AN F R : List (List ℕ)} (h : cks (2 ^ W) ((2 ^ W) ^ 32) d AP AN F s R = true) {x y : ℕ} (hxy : x + y ≤ s) :
    (∀ a < 8, a ≤ s → a + x ≠ 0 → slot W (Nat.sub (zp AP F a (s - a)) (zp AN F a (s - a))) (32 * x + y) * 2 ^ 40 ≤
      47 ^ (a + 1) * 8 ^ s * (get 0 (get [] R x) y / (2 ^ 128) ^ (3 * (min s 8 - a) + d) % 2 ^ 128)) ∧
    (8 ≤ s → slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ s) (32 * x + y) * 2 ^ 40 ≤ 8 ^ s * (get 0 (get [] R x) y / (2 ^ 128) ^ d % 2 ^ 128)) := by
  unfold cks at h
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

/-- What the check says. -/
theorem kdC_spec {W q d : ℕ} {K : List (List (List ℕ))} (h : kdC W q d K = true) {s x y : ℕ} (hs : s ≤ q) (hxy : x + y ≤ s) :
    (∀ a < 8, a ≤ s → a + x ≠ 0 → slot W (zD (2 ^ W) ((2 ^ W) ^ 32) q d a (s - a)) (32 * x + y) * 2 ^ 40 ≤
      47 ^ (a + 1) * 8 ^ s * (at3' K s x y / (2 ^ 128) ^ (3 * (min s 8 - a) + d) % 2 ^ 128)) ∧
    (8 ≤ s → slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ s) (32 * x + y) * 2 ^ 40 ≤ 8 ^ s * (at3' K s x y / (2 ^ 128) ^ d % 2 ^ 128)) := by
  unfold kdC at h
  rw [fn_eq, fn_eq, fn2_eq, fn3_eq, fn2_eq, fn2_eq, fn2_eq, fn2_eq] at h
  have h1 := al_iff h s (Nat.lt_succ_of_le hs)
  rw [fn2_eq] at h1
  exact cks_spec h1 hxy

theorem frZ_le_tw (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : frZ M l r v ≤ (tw M l r v : ℚ) / 47 := by
  by_cases h : M.Nonempty ∨ ∃ i, r i = l
  · exact (frZ_tw M l r v h).le
  · rw [frZ_zero M l r v h]; positivity

theorem hits_le (r : Z → Leaf) {l m : Leaf} (h : l ≠ m) :
    (univ.filter fun i => r i = l).card + (univ.filter fun i => r i = m).card ≤ Fintype.card Z := by
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun i _ h1 h2 => h (h1.symm.trans h2))]
  exact card_le_univ _

/-- **The two-leaf law holds for the literal `K`** if the three closed checks pass. -/
theorem kd_ok {W q : ℕ} {K : List (List (List ℕ))} (hq : q < 32) (hW : 8 ^ q * 47 ^ 8 < 2 ^ W) (hc : ∀ d < 3, kdC W q d K = true) :
    KDOK q (kdQ K) := by
  intro Z _ _ M l m x y hlm hZ hxy
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card Z = s := ⟨_, rfl⟩
  rw [hs] at hZ hxy ⊢
  have hMs : M.card ≤ s := hs ▸ card_le_univ M
  obtain ⟨c1, c2⟩ := kdC_spec (hc _ (dvl_agree l m hlm).1) hZ hxy
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hs]
  have cW : Fintype.card (M → Wd) = 47 ^ M.card := by rw [Fintype.card_fun, card_wd, Fintype.card_coe]
  have hH : ∀ r : Z → Leaf, (univ.filter fun i => r i = l).card + (univ.filter fun i => r i = m).card ≤ s := fun r => hs ▸ hits_le r hlm
  unfold kdQ
  rw [Nat.add_sub_cancel' hMs, le_div_iff₀ (by positivity)]
  rcases Nat.lt_or_ge M.card 8 with ha | ha
  · rw [min_eq_left ha.le]
    by_cases hax : M.card + x = 0
    · refine le_trans (le_of_eq ?_) (Nat.cast_nonneg _)
      rw [mul_eq_zero]; left
      unfold umean
      rw [sum_eq_zero fun r _ => ?_, zero_div]
      rw [sum_eq_zero fun v _ => ?_, zero_div]
      split_ifs with h
      · refine frZ_zero M l r v ?_
        rintro (h' | ⟨i, hi⟩)
        · have := card_pos.mpr h'; omega
        · have : 0 < (univ.filter fun i => r i = l).card := card_pos.mpr ⟨i, by simpa using hi⟩
          omega
      · rfl
    have spec := c1 _ ha hMs hax
    rw [zD_eq Nat.one_le_two_pow _ M hlm hs ha hZ, ← Fintype.sum_prod_type' (f := fun (r : Z → Leaf) (v : M → Wd) => tw M l r v *
      (((2 ^ W) ^ 32) ^ (univ.filter fun i => r i = l).card * (2 ^ W) ^ (univ.filter fun i => r i = m).card)),
      slot2 (fun p : (Z → Leaf) × (M → Wd) => tw M l p.1 p.2) (fun p => (univ.filter fun i => p.1 i = l).card)
        (fun p => (univ.filter fun i => p.1 i = m).card) (lt_of_le_of_lt hZ hq) (fun p => hH p.1) ?_ hxy, Fintype.sum_prod_type] at spec
    swap
    · refine lt_of_le_of_lt ((sum_le_sum fun p _ => (Tc_le _ _ _ : tw M l p.1 p.2 ≤ 47)).trans ?_) hW
      rw [sum_const, card_univ, Fintype.card_prod, cL, cW, smul_eq_mul, mul_assoc, ← pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hZ) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    push_cast at spec'
    have main : (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x ∧
        (univ.filter fun i => r i = m).card = y then frZ M l r v else 0) * (47 ^ (M.card + 1) * 8 ^ s) ≤
        ∑ r : Z → Leaf, ∑ v : M → Wd, if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then
          (tw M l r v : ℚ) else 0 := by
      unfold umean
      rw [cL, cW, ← sum_div]
      push_cast
      rw [div_div, pow_succ, show ((47 : ℚ) ^ M.card * 47 * 8 ^ s) = (47 ^ M.card * 8 ^ s) * 47 by ring, ← mul_assoc,
        div_mul_cancel₀ _ (by positivity), sum_mul]
      refine sum_le_sum fun r _ => ?_
      rw [sum_mul]
      refine sum_le_sum fun v _ => ?_
      split_ifs
      · exact (le_div_iff₀ (by norm_num)).mp (frZ_le_tw M l r v)
      · rw [zero_mul]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 47 ^ (M.card + 1) * 8 ^ s)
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
    have main : (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x ∧
        (univ.filter fun i => r i = m).card = y then frZ M l r v else 0) * 8 ^ s ≤
        ∑ r : Z → Leaf, if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then (1 : ℚ) else 0 := by
      rw [umean, cL]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity)]
      refine sum_le_sum fun r _ => ?_
      split_ifs
      · exact (ShrincsGolfCandidate.M167_2832.OccFirewall.umean_mono fun v => frZ_le_one M l r v).trans_eq
          (ShrincsGolfCandidate.M167_2832.OccFirewall.umean_const _ 1)
      · exact (ShrincsGolfCandidate.M167_2832.OccFirewall.umean_const _ 0).le
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 8 ^ s)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right main (by positivity : (0 : ℚ) ≤ 2 ^ 40)).trans ?_)
    · exact le_of_eq (by ring)
    · push_cast
      exact spec'
end
end P512S
