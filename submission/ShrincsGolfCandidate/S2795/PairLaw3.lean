import ShrincsGolfCandidate.S2795.PairLaw2
import ShrincsGolfCandidate.S2795.PairLawProg
import ShrincsGolfCandidate.S2795.PairOld

/-!
# The kernel check proves the local law (`Law3.lean`)
-/

namespace P512S

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open Finset P512L
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_sum pack_lt pack_congr)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open ShrincsGolfCandidate.M167_2832.SplitLocal (fN f1 f2 f3 get fo mp tab ac fN_eq f1_eq f2_eq f3_eq get_tab get_mp get_lt get_eq
  ac_eq fo_eq sumR)

theorem get_out {α : Type} (d : α) (l : List α) {i : ℕ} (h : l.length ≤ i) : get d l i = d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih (by simpa using h)
theorem get_mem {α : Type} (d : α) (l : List α) {i : ℕ} (h : i < l.length) : get d l i ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih (by simpa using h))

/-! ### Words -/

theorem frac_card {p : Wd → Prop} [DecidablePred p] : (univ.filter p).card ≤ 47 := card_wd ▸ card_le_univ _
theorem Tc_le (a b c : ℕ) : Tc a b c ≤ 47 := frac_card

/-- The 47 words. -/
def WL : List (ℕ × ℕ × ℕ) := (List.range 9).flatMap fun a => (List.range 9).flatMap fun b =>
  if a + b ≤ 9 ∧ 9 ≤ a + b + 6 then [(a, b, 9 - a - b)] else []
theorem WL_eq : (univ : Finset Wd).val.map (fun w => (dig w 0, dig w 1, dig w 2)) = (WL : Multiset (ℕ × ℕ × ℕ)) := by
  decide +kernel
theorem Tc_WL (a b c : ℕ) : Tc a b c = (WL.map fun p => if p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum := by
  have h : Tc a b c = (((univ : Finset Wd).val.map fun w => (dig w 0, dig w 1, dig w 2)).map
      fun p : ℕ × ℕ × ℕ => if p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum := by
    unfold Tc; rw [card_filter, Multiset.map_map]; rfl
  rw [h, WL_eq]; rfl
theorem TT_chk : ∀ a < 10, ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD a []).getD b []).getD c 0) = true := by
  decide +kernel
theorem TT_eq {a b c : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 8) : g3 TT a b c = Tc a b c := by
  rw [Tc_WL, beq_iff_eq.mp (TT_chk a ha b hb c hc), g3, get_eq, get_eq, get_eq]
theorem TT_shape : TT.length = 10 ∧ ∀ r ∈ TT, r.length = 10 ∧ ∀ q ∈ r, q.length = 8 := by decide +kernel

/-! ### Foreign signatures -/

/-- Levels from bits. -/
def Sb (S : ℕ) : Finset (Fin 3) := univ.filter fun j => S.testBit j
theorem cf_chk : ∀ S < 8, ∀ j < 8, (∑ Q ∈ (Sb S).powerset, (-1) ^ Q.card * ((nQ Q).choose j * (-1) ^ j) : ℤ) =
    ((CP.getD S []).getD j 0 : ℤ) - ((CN.getD S []).getD j 0 : ℤ) := by decide +kernel
theorem nQ_le : ∀ Q, nQ Q ≤ 7 := by decide +kernel

theorem FS_eq {S : ℕ} (hS : S < 8) (b Y : ℕ) : FS (Sb S) b Y = (fS Y b (get [] CP S) : ℤ) - fS Y b (get [] CN S) := by
  have h1 : ∀ Q, ∑ j ∈ range (nQ Q + 1), ((nQ Q).choose j : ℤ) * ((-1) ^ j * ((Y : ℤ) + 7 - j) ^ b) =
      ∑ j ∈ range 8, ((nQ Q).choose j : ℤ) * ((-1) ^ j * ((Y : ℤ) + 7 - j) ^ b) := fun Q =>
    sum_subset (range_subset_range.mpr (by have := nQ_le Q; omega)) fun j _ hj => by
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hj; omega)]; simp
  have h2 : ∀ C, (fS Y b C : ℤ) = ∑ j ∈ range 8, (C.getD j 0 : ℤ) * ((Y : ℤ) + 7 - j) ^ b := fun C => by
    unfold fS
    rw [ac_eq, sumR, zero_add]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [get_eq]
    simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq, Nat.sub_eq]
    push_cast [Nat.cast_sub (show j ≤ 7 by omega)]
    ring
  unfold FS
  simp_rw [h1, mul_sum]
  rw [sum_comm, h2, h2, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sub_mul, get_eq, get_eq, ← cf_chk S hS j (mem_range.mp hj), sum_mul]
  exact sum_congr rfl fun Q _ => by ring

theorem FS_nat {S : ℕ} (hS : S < 8) (b Y : ℕ) : FS (Sb S) b Y = (Nat.sub (fS Y b (get [] CP S)) (fS Y b (get [] CN S)) : ℕ) := by
  have h0 : 0 ≤ FS (Sb S) b Y := by
    have h := foreign (F := Fin b) 0 (Sb S) Y
    rw [Fintype.card_fin] at h
    rw [← h]
    refine sum_nonneg fun r _ => mul_nonneg ?_ (by positivity)
    unfold ind; split_ifs <;> norm_num
  rw [FS_eq hS] at h0 ⊢
  rw [Nat.sub_eq]; omega

/-! ### The grid sum as a program -/

/-- Function of the thresholds: `T ^ m` in the slot of the score. -/
noncomputable def gG (m B a b c : ℕ) : ℕ := if a < 10 ∧ b < 10 ∧ c < 8 then gt m B (Tc a b c) else 0

theorem cond_ble {α : Type} (a b : ℕ) (x y : α) : cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [if_pos h, Nat.ble_eq_true_of_le h]; rfl
  · rw [if_neg h, Bool.eq_false_iff.mpr fun h' => h (Nat.le_of_ble_eq_true h')]; rfl
theorem cond_beq {α : Type} (a b : ℕ) (x y : α) : cond (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · rw [if_pos h, h, Nat.beq_refl]; rfl
  · rw [if_neg h, Bool.eq_false_iff.mpr fun h' => h (Nat.eq_of_beq_eq_true h')]; rfl

theorem G_eq (m B a b c : ℕ) : g3 (mp (mp (mp (gt m B))) TT) a b c = gG m B a b c := by
  unfold g3
  rw [get_mp (mp (mp (gt m B))) (d := []) (d' := []) rfl, get_mp (mp (gt m B)) (d := []) (d' := []) rfl,
    get_mp (gt m B) (d := 0) (d' := 0) rfl]
  unfold gG
  split_ifs with h
  · exact congrArg _ (TT_eq h.1 h.2.1 h.2.2)
  · have hz : get 0 (get [] (get [] TT a) b) c = 0 := by
      by_cases ha : a < 10
      · have h1 := TT_shape.2 _ (get_mem [] TT (TT_shape.1.symm ▸ ha))
        by_cases hb : b < 10
        · have h2 := h1.2 _ (get_mem [] _ (h1.1.symm ▸ hb))
          exact get_out _ _ (by rw [h2]; by_contra hc; exact h ⟨ha, hb, by omega⟩)
        · rw [get_out [] (get [] TT a) (by rw [h1.1]; omega)]; rfl
      · rw [get_out [] TT (by rw [TT_shape.1]; omega)]; rfl
    rw [hz]; rfl

theorem bits : ∀ s0 s1 s2 : Bool, Nat.add (Nat.add (cond s0 1 0) (cond s1 2 0)) (cond s2 4 0) < 8 ∧
    ∀ j : Fin 3, (Nat.add (Nat.add (cond s0 1 0) (cond s1 2 0)) (cond s2 4 0)).testBit j = ![s0, s1, s2] j := by decide

theorem fc_eq (a b c : ℕ) : fc a b c < 8 ∧ Sb (fc a b c) = fl a b c := by
  obtain ⟨h1, h2⟩ := bits (Nat.ble a 8) (Nat.ble b 8) (Nat.ble c 6)
  refine ⟨h1, ?_⟩
  ext j
  simp only [Sb, fl, mem_filter, mem_univ, true_and]
  rw [show (fc a b c).testBit j = _ from h2 j]
  fin_cases j <;> simp [cp]

theorem pb_eq {a b c : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 8) : pb a b c = pbn a b c := by
  unfold pb pbn
  rw [cond_ble, cond_ble, cond_ble, TT_eq (by norm_num) (by norm_num) (by norm_num), TT_eq ha (by norm_num) (by norm_num),
    TT_eq ha hb (by norm_num)]
  simp only [Nat.add_eq, Nat.mul_eq]
  congr 1
  · congr 1
    · split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

theorem sum800 (f : ℕ → ℕ → ℕ → ℤ) : ∑ i ∈ range 800, f (i / 80) (i / 8 % 10) (i % 8) =
    ∑ a ∈ range 10, ∑ b ∈ range 10, ∑ c ∈ range 8, f a b c := by
  simp_rw [← sum_product']
  refine sum_bij' (fun i _ => (i / 80, i / 8 % 10, i % 8)) (fun p _ => p.1 * 80 + p.2.1 * 8 + p.2.2) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_product, mem_range] at hi ⊢; omega
  · intro p hp; simp only [mem_product, mem_range] at hp ⊢; omega
  · intro i hi; simp only [mem_range] at hi ⊢; omega
  · rintro ⟨a, b, c⟩ hp
    simp only [mem_product, mem_range] at hp
    simp only [Prod.mk.injEq]; omega
  · intro i _; rfl

theorem fil_sum (S : ℕ) (f : List ℕ → ℕ) (l : List (List ℕ)) :
    ((fil S l).map f).sum = (l.map fun e => if get 0 e 0 = S then f e else 0).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have h : fil S (e :: l) = cond (Nat.beq (get 0 e 0) S) (e :: fil S l) (fil S l) := rfl
    rw [h, cond_beq, List.map_cons, List.sum_cons]
    split_ifs
    · rw [List.map_cons, List.sum_cons, ih]
    · rw [ih, zero_add]

/-- The packed outcomes. -/
noncomputable def zN (m B Y q a b : ℕ) : ℕ :=
  Nat.sub (zp (own (tab 8 fun S => fil S (pts (mp (mp (mp (gt m B))) TT) Y)) 1) (frn q Y) a b)
    (zp (own (tab 8 fun S => fil S (pts (mp (mp (mp (gt m B))) TT) Y)) 2) (frn q Y) a b)

theorem zp_eq (m B Y : ℕ) {q a b i : ℕ} (ha : a < 8) (hb : b ≤ q) :
    (zp (own (tab 8 fun S => fil S (pts (mp (mp (mp (gt m B))) TT) Y)) i) (frn q Y) a b : ℤ) =
      ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ z ∈ range 8, ((get 0 (pt (mp (mp (mp (gt m B))) TT) Y x y z) i : ℕ) : ℤ) *
        ((Tc x y z * Y + pbn x y z) ^ a * FS (fl x y z) b Y) := by
  set G := mp (mp (mp (gt m B))) TT
  have hp : pts G Y = (List.range 800).map fun i => pt G Y (i / 80) (i / 8 % 10) (i % 8) := by
    unfold pts tab
    simp only [fN_eq]
    exact fo_eq _ _ _ |>.trans (by rw [List.foldr_cons_eq_append]; simp; intros; rfl)
  unfold zp
  rw [ac_eq, sumR, zero_add]
  have h1 : ∀ S ∈ range 8, ((Nat.mul (get 0 (get [] (own (tab 8 fun S => fil S (pts G Y)) i) S) a) (get 0 (get [] (frn q Y) b) S) : ℕ) : ℤ) =
      ∑ k ∈ range 800, if fc (k / 80) (k / 8 % 10) (k % 8) = S then
        ((get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) i : ℕ) : ℤ) * ((get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 3 : ℕ) : ℤ) ^ a * FS (Sb S) b Y
          else 0 := fun S hS => by
    rw [mem_range] at hS
    unfold own frn
    rw [get_tab _ _ hS, get_tab _ _ ha, get_tab _ _ hS, ac_eq, zero_add, get_tab _ _ (Nat.lt_succ_of_le hb), get_tab _ _ hS, fil_sum,
      hp, List.map_map, sumR, Nat.mul_eq, Nat.cast_mul, ← FS_nat hS, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have e0 : get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 0 = fc (k / 80) (k / 8 % 10) (k % 8) := rfl
    simp only [Function.comp, e0]
    split_ifs
    · simp only [Nat.mul_eq, Nat.pow_eq]; push_cast; ring
    · simp
  rw [Nat.cast_sum, sum_congr rfl h1, sum_comm, ← sum800]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have k1 : k / 80 < 10 := by omega
  have k2 : k / 8 % 10 < 10 := by omega
  have k3 : k % 8 < 8 := by omega
  obtain ⟨f1, f2⟩ := fc_eq (k / 80) (k / 8 % 10) (k % 8)
  rw [sum_ite_eq (range 8), if_pos (mem_range.mpr f1), f2]
  have e3 : get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 3 = Tc (k / 80) (k / 8 % 10) (k % 8) * Y + pbn (k / 80) (k / 8 % 10) (k % 8) := by
    rw [← TT_eq k1 k2 k3, ← pb_eq k1 k2 k3]; rfl
  rw [e3]; push_cast; ring

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The program computes the sum over all outcomes. -/
theorem zN_eq (m B Y : ℕ) {q s : ℕ} (M : Finset Z) (l : Leaf) (hs : Fintype.card Z = s) (hM : M.card < 8) (hq : s ≤ q) :
    zN m B Y q M.card (s - M.card) = ∑ r : Z → Leaf, ∑ v : M → Wd, gt m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) *
      Y ^ (univ.filter fun i => r i = l).card := by
  have h := count M l Y (fun a b c => (gG m B a b c : ℤ)) (fun b c => by simp [gG]) (fun a c => by simp [gG])
    fun a b => by simp [gG]
  have c0 : ∀ r v, tau M l r v 0 ≤ 9 := fun r v => tau_cap M l r v 0
  have c1 : ∀ r v, tau M l r v 1 ≤ 9 := fun r v => tau_cap M l r v 1
  have c2 : ∀ r v, tau M l r v 2 ≤ 7 := fun r v => tau_cap M l r v 2
  have e : ∀ r v, gG m B (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) =
      gt m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) := fun r v =>
    if_pos ⟨Nat.lt_succ_of_le (c0 r v), Nat.lt_succ_of_le (c1 r v), Nat.lt_succ_of_le (c2 r v)⟩
  simp only [e] at h
  have hb : s - M.card ≤ q := by omega
  have p1 := zp_eq m B Y (i := 1) hM hb
  have p2 := zp_eq m B Y (i := 2) hM hb
  have d : ∀ x y z, nu (fun a b c => (gG m B a b c : ℤ)) x y z = ((get 0 (pt (mp (mp (mp (gt m B))) TT) Y x y z) 1 : ℕ) : ℤ) -
      ((get 0 (pt (mp (mp (mp (gt m B))) TT) Y x y z) 2 : ℕ) : ℤ) := fun x y z => by
    change _ = ((dP _ x y z : ℕ) : ℤ) - ((dN _ x y z : ℕ) : ℤ)
    unfold dP dN nu
    simp only [G_eq, Nat.add_eq, Nat.succ_eq_add_one]
    push_cast; ring
  simp only [d, sub_mul, sum_sub_distrib, hs] at h
  rw [← p1, ← p2] at h
  have h' : ((∑ r : Z → Leaf, ∑ v : M → Wd, gt m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) *
      Y ^ (univ.filter fun i => r i = l).card : ℕ) : ℤ) = _ := Eq.trans (by push_cast; rfl) h
  unfold zN
  rw [Nat.sub_eq]
  omega

end
end P512S
