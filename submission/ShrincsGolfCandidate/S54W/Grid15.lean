-- Modified 2026-12-18 by Kasimir. Retain the laws used by the paired route.
-- Modified 2026-12-18 by Kasimir. Apply the load split of Match.CodeWTC.num_ck
-- to the same Grid15 arithmetic and both existing coefficient tables.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWTQ
import ShrincsGolfCandidate.S54W.Basis8
import ShrincsGolfCandidate.S54W.Family10
set_option debug.skipKernelTC true
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000

set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Pair54.Local11
open P512S Finset Row
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_nonneg umean_congr)
noncomputable section
attribute [local instance 10] Classical.propDecidable
variable {U q : ℕ}

abbrev EndSlot := Slot 14

def entry14 (z : EndSlot) (d : ℕ) := (Row.last.getD z.2.val []).getD d 0
def supplies (x y : EndSlot) (d : ℕ) :=
  let f := fun z : EndSlot => entry14 z d
  let agr := ShrincsGolfCandidate.CodeW.agr 2
  (agr d x.1.val y.1.val ∧ (¬agr (d+1) x.1.val y.1.val ∨ f x ≤ f y)) ∨
    (d = 2 ∧ entry14 x 2 = 0 ∧ agr 1 x.1.val y.1.val ∧ entry14 y 1 = 12)

def finalShare (M : Finset (Fin q)) (b : Fin q → EndSlot) :=
  umean EndSlot fun a => if ∀ d < 3, ∃ i ∈ M, supplies a (b i) d then (1 : ℚ) else 0

theorem indEq {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p ↔ q) :
    @ite ℚ p dp 1 0 = @ite ℚ q dq 1 0 := by split_ifs <;> simp_all

end
end Pair54.Local11
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
namespace Pair54.Local11.End15
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_sib mean_sq meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT sum_if t1 t2 t3 tN tNQ tN_U u0 u0_le u1 u1_le u2 u2_le u_sib w14 NP SigL cnt eA eH eS ex3 lu lv mean3 mean_all mean_ind mean_prod mean_two npC numC num_ck
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mean_prod mean_two mom mom_split mom_succ nQ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PWS
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_congr umean_mul_left umean_mul_right umean_sum)
open Finset
open PWL (SigL cnt mean_all mean3)
variable {I : Type} [Fintype I] [DecidableEq I]
def dg (k : Fin 255) (d : ℕ) := (Row.last.getD k.val []).getD d 0
theorem dg_spec (k : Fin 255) : dg k 0 ≤ 9 ∧ dg k 1 ≤ 12 ∧ dg k 2 ≤ 17 ∧ dg k 0 + dg k 1 + dg k 2 = 17 := by
  revert k; unfold dg; decide +kernel

/-- Words with digits below `a`, `b`, `c`. -/
def nQ (a b c : ℕ) : ℕ := ∑ k : Fin 255, if dg k 0 < a ∧ dg k 1 < b ∧ dg k 2 < c then 1 else 0

/-- Largest level-0 digit plus one that `y` gives to targets at leaf `l`; same for level 1 and the guard. -/
def u0 (l : Fin 4) (y : SigL) : ℕ := if l.val / 2 = y.1.val / 2 then dg y.2 0 + 1 else 10
def u1 (l : Fin 4) (y : SigL) : ℕ := if l = y.1 then dg y.2 1 + 1 else if l.val / 2 = y.1.val / 2 then 13 else 0
def u2 (l : Fin 4) (y : SigL) : ℕ := if l = y.1 then dg y.2 2 + 1 else if l.val / 2 = y.1.val / 2 ∧ dg y.2 1 = 12 then 1 else 0
/-- The three maxima over the signatures `M`. -/
def U0 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u0 l (h i)
def U1 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u1 l (h i)
def U2 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u2 l (h i)
/-- Covered words at leaf `l`. -/
def nU (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := nQ (U0 M h l) (U1 M h l) (U2 M h l)

theorem u0_le (l y) : u0 l y ≤ 10 := by unfold u0; have := dg_spec y.2; split_ifs <;> omega
theorem u1_le (l y) : u1 l y ≤ 13 := by unfold u1; have := dg_spec y.2; split_ifs <;> omega
theorem u2_le (l y) : u2 l y ≤ 20 := by unfold u2; have := dg_spec y.2; split_ifs <;> omega
theorem nQ_c0 (a b : ℕ) : nQ a b 0 = 0 := by unfold nQ; simp
theorem nQ_full : nQ 10 13 20 = 255 := by
  unfold nQ; rw [sum_congr rfl fun k _ => if_pos (by have := dg_spec k; omega)]; simp

/-- Sum over the words of a condition that says: digits below `a`, `b`, `c`, if `G`. -/
theorem sum_if {G : Prop} [Decidable G] {a b c : ℕ} {Q : Fin 255 → Prop} [DecidablePred Q] (h : ∀ k, Q k ↔ G ∧ dg k 0 < a ∧ dg k 1 < b ∧ dg k 2 < c) :
    (∑ k, if Q k then 1 else 0) = if G then nQ a b c else 0 := by
  simp only [h]; by_cases g : G <;> simp [g, nQ]

/-- Signatures with all three coordinates at most `(a, b, c)`. -/
def cA (a b c : ℕ) : ℕ := nQ a b c + (if 13 ≤ b then nQ a (if c = 0 then 12 else 13) 20 else 0) + if 10 ≤ a then 510 else 0
theorem cnt_A (l : Fin 4) (a b c : ℕ) : cnt (fun y => u0 l y ≤ a ∧ u1 l y ≤ b ∧ u2 l y ≤ c) = cA a b c := by
  have own : ∀ l : Fin 4, (∑ k, if u0 l (l, k) ≤ a ∧ u1 l (l, k) ≤ b ∧ u2 l (l, k) ≤ c then 1 else 0) = nQ a b c := fun l =>
    (sum_if (G := True) (a := a) (b := b) (c := c) fun k => by simp [u0, u1, u2]).trans (if_pos trivial)
  have sib : ∀ l m : Fin 4, l ≠ m → l.val / 2 = m.val / 2 → (∑ k, if u0 l (m, k) ≤ a ∧ u1 l (m, k) ≤ b ∧ u2 l (m, k) ≤ c then 1 else 0) =
      if 13 ≤ b then nQ a (if c = 0 then 12 else 13) 20 else 0 := fun l m h1 h2 => sum_if fun k => by
    have := dg_spec k
    simp only [u0, u1, u2, h1, h2, if_true, if_false, true_and]
    split_ifs <;> omega
  have far : ∀ l m : Fin 4, l.val / 2 ≠ m.val / 2 → (∑ k, if u0 l (m, k) ≤ a ∧ u1 l (m, k) ≤ b ∧ u2 l (m, k) ≤ c then 1 else 0) = if 10 ≤ a then 255 else 0 := fun l m h2 => by
    have h1 : l ≠ m := fun h => h2 (by rw [h])
    simp only [u0, u1, u2, h1, h2, if_false, false_and, Nat.zero_le, and_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> rfl
  unfold PWL.cnt cA
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl with rfl | rfl | rfl | rfl
  · rw [own, sib 0 1 (by decide) (by decide), far 0 2 (by decide), far 0 3 (by decide)]; split_ifs <;> omega
  · rw [own, sib 1 0 (by decide) (by decide), far 1 2 (by decide), far 1 3 (by decide)]; split_ifs <;> omega
  · rw [own, sib 2 3 (by decide) (by decide), far 2 0 (by decide), far 2 1 (by decide)]; split_ifs <;> omega
  · rw [own, sib 3 2 (by decide) (by decide), far 3 0 (by decide), far 3 1 (by decide)]; split_ifs <;> omega

/-- Two sibling leaves. -/
def cS (a c d : ℕ) : ℕ := nQ a (if d = 0 then 12 else 13) c + nQ a (if c = 0 then 12 else 13) d + if 10 ≤ a then 510 else 0
theorem cnt_S (l : Fin 4) (a c d : ℕ) : cnt (fun y => u0 l y ≤ a ∧ u2 l y ≤ c ∧ u2 (sb l) y ≤ d) = cS a c d := by
  have own : ∀ l m : Fin 4, l ≠ m → m.val / 2 = l.val / 2 → ∀ c d, (∑ k, if u0 l (l, k) ≤ a ∧ u2 l (l, k) ≤ c ∧ u2 m (l, k) ≤ d then 1 else 0) = nQ a (if d = 0 then 12 else 13) c :=
    fun l m h1 h2 c d => (sum_if (G := True) (a := a) (b := if d = 0 then 12 else 13) (c := c) fun k => by
      have := dg_spec k
      simp only [u0, u2, h1.symm, h2, if_true, if_false, true_and]
      split_ifs <;> omega).trans (if_pos trivial)
  have sib : ∀ l m : Fin 4, l ≠ m → l.val / 2 = m.val / 2 → (∑ k, if u0 l (m, k) ≤ a ∧ u2 l (m, k) ≤ c ∧ u2 m (m, k) ≤ d then 1 else 0) = nQ a (if c = 0 then 12 else 13) d :=
    fun l m h1 h2 => by
      rw [← own m l h1.symm h2 d c]
      refine sum_congr rfl fun k _ => ?_
      have : u0 l (m, k) = u0 m (m, k) := by simp [u0, h2]
      rw [this]; simp only [and_comm (a := u2 l (m, k) ≤ c)]
  have far : ∀ l m n : Fin 4, l.val / 2 ≠ n.val / 2 → m.val / 2 ≠ n.val / 2 → (∑ k, if u0 l (n, k) ≤ a ∧ u2 l (n, k) ≤ c ∧ u2 m (n, k) ≤ d then 1 else 0) = if 10 ≤ a then 255 else 0 :=
    fun l m n h2 h3 => by
      have h1 : l ≠ n := fun h => h2 (by rw [h])
      have h4 : m ≠ n := fun h => h3 (by rw [h])
      simp only [u0, u2, h1, h2, h3, h4, if_false, false_and, Nat.zero_le, and_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      split_ifs <;> rfl
  unfold PWL.cnt cS
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl with rfl | rfl | rfl | rfl
  · rw [show sb 0 = 1 from rfl, own 0 1 (by decide) (by decide), sib 0 1 (by decide) (by decide), far 0 1 2 (by decide) (by decide), far 0 1 3 (by decide) (by decide)]; split_ifs <;> omega
  · rw [show sb 1 = 0 from rfl, own 1 0 (by decide) (by decide), sib 1 0 (by decide) (by decide), far 1 0 2 (by decide) (by decide), far 1 0 3 (by decide) (by decide)]; split_ifs <;> omega
  · rw [show sb 2 = 3 from rfl, own 2 3 (by decide) (by decide), sib 2 3 (by decide) (by decide), far 2 3 0 (by decide) (by decide), far 2 3 1 (by decide) (by decide)]; split_ifs <;> omega
  · rw [show sb 3 = 2 from rfl, own 3 2 (by decide) (by decide), sib 3 2 (by decide) (by decide), far 3 2 0 (by decide) (by decide), far 3 2 1 (by decide) (by decide)]; split_ifs <;> omega

/-- Two leaves in different halves: each half counts for one of them. -/
def cH (b c : ℕ) : ℕ := nQ 10 b c + if 13 ≤ b then nQ 10 (if c = 0 then 12 else 13) 20 else 0
theorem cnt_H (l m : Fin 4) (h : l.val / 2 ≠ m.val / 2) (b c b' c' : ℕ) : cnt (fun y => (u1 l y ≤ b ∧ u2 l y ≤ c) ∧ u1 m y ≤ b' ∧ u2 m y ≤ c') = cH b c + cH b' c' := by
  have z : ∀ (l n : Fin 4) k, l.val / 2 ≠ n.val / 2 → u1 l (n, k) = 0 ∧ u2 l (n, k) = 0 := fun l n k h2 => by
    have h1 : l ≠ n := fun h => h2 (by rw [h])
    simp [u1, u2, h1, h2]
  have own : ∀ (l : Fin 4) b c, (∑ k, if u1 l (l, k) ≤ b ∧ u2 l (l, k) ≤ c then 1 else 0) = nQ 10 b c := fun l b c =>
    (sum_if (G := True) (a := 10) (b := b) (c := c) fun k => by have := dg_spec k; simp [u1, u2]; omega).trans (if_pos trivial)
  have sib : ∀ (l m : Fin 4) b c, l ≠ m → l.val / 2 = m.val / 2 → (∑ k, if u1 l (m, k) ≤ b ∧ u2 l (m, k) ≤ c then 1 else 0) =
      if 13 ≤ b then nQ 10 (if c = 0 then 12 else 13) 20 else 0 := fun l m b c h1 h2 => sum_if fun k => by
    have := dg_spec k
    simp only [u1, u2, h1, h2, if_true, if_false, true_and]
    split_ifs <;> omega
  have half : ∀ (l m n : Fin 4) b c b' c', m.val / 2 ≠ n.val / 2 → (∑ k, if (u1 l (n, k) ≤ b ∧ u2 l (n, k) ≤ c) ∧ u1 m (n, k) ≤ b' ∧ u2 m (n, k) ≤ c' then 1 else 0) =
      ∑ k, if u1 l (n, k) ≤ b ∧ u2 l (n, k) ≤ c then 1 else 0 := fun l m n b c b' c' h => sum_congr rfl fun k _ => by simp [z m n k h]
  have half' : ∀ (l m n : Fin 4) b c b' c', l.val / 2 ≠ n.val / 2 → (∑ k, if (u1 l (n, k) ≤ b ∧ u2 l (n, k) ≤ c) ∧ u1 m (n, k) ≤ b' ∧ u2 m (n, k) ≤ c' then 1 else 0) =
      ∑ k, if u1 m (n, k) ≤ b' ∧ u2 m (n, k) ≤ c' then 1 else 0 := fun l m n b c b' c' h => sum_congr rfl fun k _ => by simp [z l n k h]
  have pr : ∀ (l : Fin 4) b c, (∑ k, if u1 l (l, k) ≤ b ∧ u2 l (l, k) ≤ c then 1 else 0) + (∑ k, if u1 l (sb l, k) ≤ b ∧ u2 l (sb l, k) ≤ c then 1 else 0) = cH b c := fun l b c => by
    rw [own, sib l (sb l) b c (by revert l; decide) (by revert l; decide)]; rfl
  unfold PWL.cnt
  rw [Fintype.sum_prod_type]
  have s4 : ∀ f : Fin 4 → ℕ, ∑ x, f x = f l + f (sb l) + (f m + f (sb m)) := by
    intro f
    rw [Fin.sum_univ_four]
    revert h; revert l m
    have : ∀ l m : Fin 4, l.val / 2 ≠ m.val / 2 → (l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) ∧ (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) := by decide
    intro l m h
    obtain ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ := this l m h <;> first | exact absurd rfl h | (exfalso; revert h; decide) | (simp [sb]; try omega)
  rw [s4]
  have e1 : (sb l).val / 2 = l.val / 2 := sb2 l
  have e2 : (sb m).val / 2 = m.val / 2 := sb2 m
  rw [half l m l _ _ _ _ h.symm, half l m (sb l) _ _ _ _ (by rw [e1]; exact h.symm), half' l m m _ _ _ _ h, half' l m (sb m) _ _ _ _ (by rw [e2]; exact h), pr, pr]
/-- `nQ`, cut off outside the box of the maxima. -/
def tN (a b c : ℕ) : ℕ := if a ≤ 10 ∧ b ≤ 13 ∧ c ≤ 20 then nQ a b c else 0
def S1 : ℕ → ℚ := bx 10 13 20 (fun a b c => tN a b c) cA
def S2 : ℕ → ℚ := bx 10 13 20 (fun a b c => (tN a b c : ℚ) ^ 2) cA
def SS : ℕ → ℚ := bx 10 20 20 (fun a c d => (tN a 13 c : ℚ) * tN a 13 d) cS
def SH (a : ℕ) : ℚ := ∑ j ∈ range 14, ∑ k ∈ range 21, D2 (fun b c => (tN 10 b c : ℚ)) j k * (cH j k : ℚ) ^ a
def HH (a : ℕ) : ℚ := ∑ m ∈ range (a + 1), SH m * SH (a - m) * (a.choose m : ℚ)

variable (M : Finset I)
theorem U0_le (h l) : U0 M h l ≤ 10 := Finset.sup_le fun _ _ => u0_le _ _
theorem U1_le (h l) : U1 M h l ≤ 13 := Finset.sup_le fun _ _ => u1_le _ _
theorem U2_le (h l) : U2 M h l ≤ 20 := Finset.sup_le fun _ _ => u2_le _ _
theorem tN_U (h l) : tN (U0 M h l) (U1 M h l) (U2 M h l) = nU M h l := if_pos ⟨U0_le M h l, U1_le M h l, U2_le M h l⟩

theorem t1 (y z : ℕ) : tN 11 y z = 0 := if_neg (by omega)
theorem t2 (x z : ℕ) : tN x 14 z = 0 := if_neg (by omega)
theorem t3 (x y : ℕ) : tN x y 21 = 0 := if_neg (by omega)

theorem mean_n (l : Fin 4) : umean (I → SigL) (fun h => (nU M h l : ℚ)) = S1 M.card / 1020 ^ M.card := by
  simp only [← tN_U]
  exact mean3 M (fun a b c => (tN a b c : ℚ)) (u0_le l) (u1_le l) (u2_le l) (fun _ _ => by simp [t1]) (fun _ _ => by simp [t2]) (fun _ _ => by simp [t3]) (cnt_A l)
theorem mean_sq (l : Fin 4) : umean (I → SigL) (fun h => (nU M h l : ℚ) * nU M h l) = S2 M.card / 1020 ^ M.card := by
  simp only [← tN_U, ← sq]
  exact mean3 M (fun a b c => (tN a b c : ℚ) ^ 2) (u0_le l) (u1_le l) (u2_le l) (fun _ _ => by simp [t1]) (fun _ _ => by simp [t2]) (fun _ _ => by simp [t3]) (cnt_A l)

theorem nU_z {h : I → SigL} {l : Fin 4} (e : U2 M h l = 0) : nU M h l = 0 := by unfold nU; rw [e, nQ_c0]
theorem u_sib (l y) : u0 (sb l) y = u0 l y ∧ (u2 (sb l) y = 0 ∨ u1 l y = 13) := by
  obtain ⟨m, k⟩ := y
  have := dg_spec k
  have e := sb2 l
  have ne : ∀ l m : Fin 4, sb l = m → l ≠ m := by decide
  have ne := ne l m
  unfold u0 u1 u2
  simp only [e, true_and]
  by_cases a : sb l = m
  · have b := ne a
    have : l.val / 2 = m.val / 2 := by rw [← e, a]
    simp [a, b, this]
  · by_cases b : l = m
    · subst b; simp [a]; omega
    · by_cases c : l.val / 2 = m.val / 2
      · simp [a, b, c]
      · simp [a, b, c]
/-- Two sibling leaves are both covered only if both have signatures below their level-1 node. -/
theorem nU_sib (h : I → SigL) (l : Fin 4) : (nU M h l : ℚ) * nU M h (sb l) = (tN (U0 M h l) 13 (U2 M h l) : ℚ) * tN (U0 M h l) 13 (U2 M h (sb l)) := by
  have e0 : ∀ l, U0 M h (sb l) = U0 M h l := fun l => by unfold U0; simp only [(u_sib l _).1]
  have e1 : ∀ l, U2 M h (sb l) ≠ 0 → U1 M h l = 13 := fun l hz => by
    obtain ⟨i, hi, hp⟩ := Finset.lt_sup_iff.mp (Nat.pos_of_ne_zero hz)
    refine le_antisymm (U1_le M h l) ?_
    rw [← ((u_sib l (h i)).2.resolve_left (by omega))]
    exact Finset.le_sup (f := fun i => u1 l (h i)) hi
  have tz : ∀ a, tN a 13 0 = 0 := fun a => by unfold tN; rw [nQ_c0, ite_self]
  by_cases a : U2 M h l = 0
  · rw [nU_z M a, a, tz, Nat.cast_zero, zero_mul, zero_mul]
  by_cases b : U2 M h (sb l) = 0
  · rw [nU_z M b, b, tz, Nat.cast_zero, mul_zero, mul_zero]
  have ss : sb (sb l) = l := sbb l
  have x1 := e1 l b
  have x2 := e1 (sb l) (by rw [ss]; exact a)
  rw [← tN_U, ← tN_U, e0, x1, x2]
theorem mean_sib (l : Fin 4) : umean (I → SigL) (fun h => (nU M h l : ℚ) * nU M h (sb l)) = SS M.card / 1020 ^ M.card := by
  simp only [nU_sib]
  exact mean3 M (fun a c d => (tN a 13 c : ℚ) * tN a 13 d) (u0_le l) (u2_le l) (u2_le (sb l)) (fun _ _ => by simp [t1]) (fun _ _ => by simp [t3]) (fun _ _ => by simp [t3]) (cnt_S l)

/-- Leaves in different halves are both covered only if both halves have signatures. -/
theorem nU_far (h : I → SigL) {l m : Fin 4} (hl : l.val / 2 ≠ m.val / 2) : (nU M h l : ℚ) * nU M h m = (tN 10 (U1 M h l) (U2 M h l) : ℚ) * tN 10 (U1 M h m) (U2 M h m) := by
  have e1 : ∀ l m : Fin 4, l.val / 2 ≠ m.val / 2 → U2 M h m ≠ 0 → U0 M h l = 10 := fun l m hl hz => by
    obtain ⟨i, hi, hp⟩ := Finset.lt_sup_iff.mp (Nat.pos_of_ne_zero hz)
    refine le_antisymm (U0_le M h l) ?_
    have : u0 l (h i) = 10 := by
      unfold u2 at hp
      unfold u0
      rw [if_neg]
      intro e
      rw [← e] at hp
      split_ifs at hp with a b
      · exact hl (by rw [e, a])
      · exact hl b.1.symm
      · omega
    rw [← this]
    exact Finset.le_sup (f := fun i => u0 l (h i)) hi
  have tz : ∀ b, tN 10 b 0 = 0 := fun a => by unfold tN; rw [nQ_c0, ite_self]
  by_cases a : U2 M h l = 0
  · rw [nU_z M a, a, tz, Nat.cast_zero, zero_mul, zero_mul]
  by_cases b : U2 M h m = 0
  · rw [nU_z M b, b, tz, Nat.cast_zero, mul_zero, mul_zero]
  rw [← tN_U, ← tN_U, e1 l m hl b, e1 m l hl.symm a]
theorem mean_far {l m : Fin 4} (hl : l.val / 2 ≠ m.val / 2) : umean (I → SigL) (fun h => (nU M h l : ℚ) * nU M h m) = HH M.card / 1020 ^ M.card := by
  have ex : ∀ h l, (tN 10 (U1 M h l) (U2 M h l) : ℚ) = ∑ j ∈ range 14, ∑ k ∈ range 21, D2 (fun b c => (tN 10 b c : ℚ)) j k * if ∀ x ∈ M, u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k then 1 else 0 :=
    fun h l => by
      rw [tel2 (fun b c => (tN 10 b c : ℚ)) (U1_le M h l) (U2_le M h l) (fun _ => by simp [t2]) (fun _ => by simp [t3])]
      unfold U1 U2
      simp only [Finset.sup_le_iff, ← forall_and]
  have e : ∀ h, (nU M h l : ℚ) * nU M h m = ∑ j ∈ range 14, ∑ k ∈ range 21, ∑ j' ∈ range 14, ∑ k' ∈ range 21,
      D2 (fun b c => (tN 10 b c : ℚ)) j k * D2 (fun b c => (tN 10 b c : ℚ)) j' k' *
        if ∀ x ∈ M, (u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k' then 1 else 0 := fun h => by
    rw [nU_far M h hl, ex h l, ex h m, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k' _ => ?_
    have i : (∀ x ∈ M, (u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k') ↔ (∀ x ∈ M, u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ ∀ x ∈ M, u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k' :=
      ⟨fun c => ⟨fun x hx => (c x hx).1, fun x hx => (c x hx).2⟩, fun c x hx => ⟨c.1 x hx, c.2 x hx⟩⟩
    simp only [i]
    exact itA _ _ _ _
  simp only [e, umean_sum, umean_mul_left]
  have e2 : ∀ j k j' k', umean (I → SigL) (fun h => if ∀ x ∈ M, (u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k' then 1 else 0) =
      (∑ s ∈ range (M.card + 1), (cH j k : ℚ) ^ s * (cH j' k' : ℚ) ^ (M.card - s) * (M.card.choose s : ℚ)) / 1020 ^ M.card := fun j k j' k' => by
    rw [mean_all M fun y => (u1 l y ≤ j ∧ u2 l y ≤ k) ∧ u1 m y ≤ j' ∧ u2 m y ≤ k', cnt_H l m hl, div_pow, ← add_pow]; push_cast; rfl
  simp only [e2]
  unfold HH SH
  simp only [← mul_div_assoc, ← sum_div]
  congr 1
  generalize D2 (fun b c => (tN 10 b c : ℚ)) = D
  -- both sides are sums over `s`, `j`, `k`, `j'`, `k'`
  have r : ∀ s, (∑ j ∈ range 14, ∑ k ∈ range 21, D j k * (cH j k : ℚ) ^ s) * (∑ j ∈ range 14, ∑ k ∈ range 21, D j k * (cH j k : ℚ) ^ (M.card - s)) * (M.card.choose s : ℚ) =
      ∑ j ∈ range 14, ∑ k ∈ range 21, ∑ j' ∈ range 14, ∑ k' ∈ range 21, D j k * D j' k' * ((cH j k : ℚ) ^ s * (cH j' k' : ℚ) ^ (M.card - s) * (M.card.choose s : ℚ)) := fun s => by
    rw [sum_mul, sum_mul]; refine sum_congr rfl fun j _ => ?_
    rw [sum_mul, sum_mul]; refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, sum_mul]; refine sum_congr rfl fun j' _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun k' _ => by ring
  symm
  rw [sum_congr rfl fun s _ => r s]
  simp only [mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun j' _ => ?_
  rw [sum_comm]

/-- Mean covered share for `a` signatures, and its second moment. -/
def r1 (a : ℕ) : ℚ := S1 a / (255 * 1020 ^ a)
def r2 (a : ℕ) : ℚ := (S2 a + SS a + 2 * HH a) / (255 * 1020 * 1020 ^ a)

open ShrincsGolfCandidate.CodeW (agr)
def meetL (d : ℕ) (x y : SigL) : Prop :=
  (agr 2 d x.1.val y.1.val ∧ (¬ agr 2 (d + 1) x.1.val y.1.val ∨ dg x.2 d ≤ dg y.2 d)) ∨ d = 2 ∧ dg x.2 2 = 0 ∧ agr 2 1 x.1.val y.1.val ∧ dg y.2 1 = 12
theorem levels (l : Fin 4) (k : Fin 255) (y : SigL) : (meetL 0 (l, k) y ↔ dg k 0 < u0 l y) ∧ (meetL 1 (l, k) y ↔ dg k 1 < u1 l y) ∧ (meetL 2 (l, k) y ↔ dg k 2 < u2 l y) := by
  obtain ⟨m, v⟩ := y
  obtain ⟨a1, a2, a3, a4⟩ := dg_spec k
  obtain ⟨b1, b2, b3, b4⟩ := dg_spec v
  have hl := l.isLt
  have hm := m.isLt
  unfold meetL agr u0 u1 u2
  simp only [Fin.ext_iff]
  norm_num
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

section
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ} (T : Finset (Fin q))
theorem share_eq (h : Fin q → SigL) :
    finalShare T h = (∑ l, (nU T h l : ℚ)) / 1020 := by
  have e : ∀ l k, (∀ d < 3, ∃ i ∈ T, supplies (l,k) (h i) d) ↔
      dg k 0 < U0 T h l ∧ dg k 1 < U1 T h l ∧ dg k 2 < U2 T h l := fun l k => by
    unfold U0 U1 U2
    simp only [Finset.lt_sup_iff]
    change (∀ d < 3, ∃ i ∈ T, meetL d (l,k) (h i)) ↔ _
    simp only [← (levels l k _).1, ← (levels l k _).2.1, ← (levels l k _).2.2]
    constructor
    · exact fun H => ⟨H 0 (by omega), H 1 (by omega), H 2 (by omega)⟩
    · rintro ⟨a, b, c⟩ d hd
      have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl | rfl
      exacts [a, b, c]
  unfold finalShare umean nU nQ
  change (∑ a : SigL, if ∀ d < 3, ∃ i ∈ T, supplies a (h i) d then (1:ℚ) else 0) /
    (Fintype.card SigL : ℚ) = _
  simp only [SigL, Fintype.sum_prod_type, e, Fintype.card_prod, Fintype.card_fin]
  norm_num
theorem second : umean (Fin q → SigL) (fun h => finalShare T h * finalShare T h) = r2 T.card := by
  have e : ∀ h, finalShare T h * finalShare T h = (∑ l, ∑ m, (nU T h l : ℚ) * nU T h m) * (1 / 1020 ^ 2) := fun h => by
    rw [share_eq, ← Finset.sum_mul_sum]; ring
  simp only [e, umean_mul_right, umean_sum]
  have q : ∀ l, ∑ m, umean (Fin q → SigL) (fun h => (nU T h l : ℚ) * nU T h m) = (S2 T.card + SS T.card + 2 * HH T.card) / 1020 ^ T.card := fun l => by
    rw [Fin.sum_univ_four]
    have s := mean_sib T l
    have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl with rfl | rfl | rfl | rfl
    · change umean (Fin q → SigL) (fun h => (nU T h 0 : ℚ) * nU T h 1) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (Fin q → SigL) (fun h => (nU T h 1 : ℚ) * nU T h 0) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (Fin q → SigL) (fun h => (nU T h 2 : ℚ) * nU T h 3) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (Fin q → SigL) (fun h => (nU T h 3 : ℚ) * nU T h 2) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
  simp only [q, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold r2
  have n : (1020 : ℚ) ^ T.card ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem first : r1 T.card = umean (Fin q → SigL) (fun h => finalShare T h) := by
  simp only [share_eq, div_eq_mul_inv (∑ _, _), umean_mul_right, umean_sum, mean_n, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold r1
  have n : (1020 : ℚ) ^ T.card ≠ 0 := by positivity
  push_cast
  field_simp
  ring
end
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open PWS
open PD0
open PDW
open P512
open PW
open ShrincsGolfCandidate.M167_2832.SplitFast (nth forceL forceL_eq)
open PWL (eA eS eH c0' numC)
/-! ### Word counts -/
def wt14T : List (List ℕ) := [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1], [4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 0], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0], [0, 1, 1, 1, 2, 2, 2, 2, 2, 0, 0, 0, 0]]
noncomputable def wt14xy (x y : ℕ) : ℕ := nth 0 (nth [] wt14T x) y
def ps14 : List (List ℕ) := [[0, 4, 7, 10, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30], [0, 4, 7, 10, 13, 16, 18, 20, 22, 24, 26, 28, 30, 32], [0, 3, 6, 9, 12, 15, 17, 19, 21, 23, 25, 27, 29, 31], [0, 3, 6, 9, 12, 15, 17, 19, 21, 23, 25, 27, 29, 31], [0, 3, 6, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 30], [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 26], [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 25], [0, 1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 20, 20], [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 17, 17, 17], [0, 0, 1, 2, 3, 5, 7, 9, 11, 13, 13, 13, 13, 13]]
noncomputable def nRowW (b c x : ℕ) : ℕ :=
  cond (Nat.beq c 0) 0 (Nat.sub (nth 0 (nth [] ps14 x) b) (nth 0 (nth [] ps14 x) (Nat.min b (Nat.sub (Nat.sub 18 x) c))))

theorem w14 : Row.last = (List.range 10).flatMap fun x => (List.range 13).flatMap fun y => List.replicate (wt14xy x y) [x, y, 17 - x - y] := by decide +kernel
theorem wt14xy_zero : ∀ x < 10, ∀ y < 13, 17 < x + y → wt14xy x y = 0 := by decide +kernel
theorem ps14_ok : ∀ x < 10, ∀ k ≤ 13, nth 0 (nth [] ps14 x) k = ∑ y ∈ range k, wt14xy x y := by decide +kernel

theorem nQ_sum (a b c : ℕ) : nQ a b c = ∑ x ∈ range 10, ∑ y ∈ range 13, if x < a ∧ y < b ∧ 17 - x - y < c then wt14xy x y else 0 := by
  have L := Row.last_size
  have e := sum_getD (fun w : List ℕ => if w.getD 0 0 < a ∧ w.getD 1 0 < b ∧ w.getD 2 0 < c then 1 else 0) [] (Row.last)
  rw [L, w14, sum_fm, sum_lr, ← w14] at e
  unfold nQ dg
  rw [← Finset.sum_range fun k => if ((Row.last).getD k []).getD 0 0 < a ∧ ((Row.last).getD k []).getD 1 0 < b ∧ ((Row.last).getD k []).getD 2 0 < c then 1 else 0]
  refine e.trans (sum_congr rfl fun x _ => ?_)
  rw [sum_fm, sum_lr]
  refine sum_congr rfl fun y _ => ?_
  rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
  by_cases h : x < a ∧ y < b ∧ 17 - x - y < c <;> simp [h]

theorem nQ_row {a b c : ℕ} (ha : a ≤ 10) (hb : b ≤ 13) : nQ a b c = sumG (nRowW b c) (List.range a) := by
  rw [nQ_sum, sumG_eq, sum_lr]
  have : range a = (range 10).filter fun x => x < a := by ext x; simp; omega
  rw [this, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  have hx := mem_range.mp hx
  by_cases h : x < a
  · rw [if_pos h]
    unfold nRowW
    cases c with
    | zero =>
      simp only [Nat.beq_refl, cond_true]
      exact sum_eq_zero fun y _ => if_neg (by omega)
    | succ c' =>
      change _ = nth 0 (nth [] ps14 x) b - nth 0 (nth [] ps14 x) (min b (18 - x - (c' + 1)))
      rw [ps14_ok x hx b hb, ps14_ok x hx _ (le_trans (min_le_left _ _) hb)]
      have hsub : ∑ y ∈ range b, wt14xy x y - ∑ y ∈ range (min b (18 - x - (c' + 1))), wt14xy x y =
          ∑ y ∈ range b, if min b (18 - x - (c' + 1)) ≤ y then wt14xy x y else 0 := by
        have hsp : ∑ y ∈ range b, wt14xy x y =
            (∑ y ∈ range (min b (18 - x - (c' + 1))), wt14xy x y) +
            (∑ y ∈ range b, if min b (18 - x - (c' + 1)) ≤ y then wt14xy x y else 0) := by
          rw [← sum_filter_add_sum_filter_not (range b) (fun y => y < min b (18 - x - (c' + 1))) (fun y => wt14xy x y)]
          congr 1
          · refine sum_congr (by ext y; simp only [mem_filter, mem_range]; omega) fun _ _ => rfl
          · rw [sum_filter]; refine sum_congr rfl fun y _ => by split_ifs <;> omega
        omega
      rw [hsub]
      have rb : range b = (range 13).filter fun y => y < b := by ext y; simp; omega
      rw [rb, sum_filter]
      refine sum_congr rfl fun y hy => ?_
      have hy := mem_range.mp hy
      by_cases hyb : y < b
      · rw [if_pos hyb]
        by_cases h18 : 17 < x + y
        · rw [wt14xy_zero x hx y hy h18]; split_ifs <;> rfl
        · split_ifs <;> omega
      · rw [if_neg hyb, if_neg (by omega)]
  · rw [if_neg h]; exact sum_eq_zero fun y _ => if_neg fun c => h c.1

def NP : ℕ := 0xfffffffbf4ebdfd1c1b0a0907f6d5a483626170a0000f5f5f5f1eae1d5c7b7a696867563503f2f2114090000e4e4e4e0d9d0c4b6a69585756452413224180e060000d4d4d4d0c9c0b4a696857565544435281c120a040000c2c2c2beb7aea294847363534436291e140c06020000aeaeaeaaa39a8e80705f4f4134281d140c06020000009a9a9a968f867a6c5c4b3d31261c130c060200000000868686827b72665848392d231a120b060200000000007272726e675e524436291f17100a05020000000000005b5b5b5750473b2f241a130d08040100000000000000444444403930271e160f0a06030100000000000000002d2d2d29221c16100b07040201000000000000000000171717130f0c0906040201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f2f2f2eee7ded2c4b4a3938372614f3e2e2013080000e8e8e8e4ddd4c8baaa99897968574535271b10070000d7d7d7d3ccc3b7a999887868574636281c120a040000c7c7c7c3bcb3a7998978685847382a1e140c06020000b5b5b5b1aaa1958777665646372a1e140c0602000000a3a3a39f988f837565544436291e140c0602000000009191918d867d7163534234281d140c060200000000007f7f7f7b746b5f514132261c130c06020000000000006d6d6d6962594d3f31241a120b060200000000000000585858544d44382c2117100a050200000000000000004242423e372e251c140d0804010000000000000000002c2c2c28211b150f0a06030100000000000000000000171717130f0c0906040201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1e1e1ddd6cdc1b3a392827363534334261a0f060000d7d7d7d3ccc3b7a9998878695949392b1f150c050000c6c6c6c2bbb2a6988877675848382a1e140c06020000b6b6b6b2aba2968878675748382a1e140c0602000000a6a6a6a29b928678685747382a1e140c060200000000969696928b8276685847372a1e140c06020000000000868686827b7266584837291e140c0602000000000000767676726b62564838291d140c060200000000000000666666625b5246382a1d130c060200000000000000005353534f483f33271c120b06020000000000000000003f3f3f3b342b2219110a0502000000000000000000002a2a2a261f19130d0804010000000000000000000000161616120e0b0805030100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdcdcdc9c2b9ad9f8f7e6f615345372a1e140b040000c3c3c3bfb8afa39585746557493b2d21170f08030000b2b2b2aea79e928474635446382a1e140c0602000000a4a4a4a099908476665546382a1e140c060200000000969696928b8276685847382a1e140c06020000000000888888847d74685a4a392a1e140c06020000000000007a7a7a766f665a4c3c2b1e140c0602000000000000006c6c6c6861584c3e2e1f140c060200000000000000005e5e5e5a534a3e3022150c06020000000000000000004d4d4d4942392d21160c0602000000000000000000003b3b3b3730271e150d06020000000000000000000000282828241d17110b0602000000000000000000000000151515110d0a0704020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4b4b4b0a9a0948676675a4e42362a1f150d06010000aaaaaaa69f968a7c6c5d5044382c20160e08030000009c9c9c9891887c6e5e4f42362a1e140c0602000000009090908c857c70625243362a1e140c06020000000000848484807970645646372a1e140c0602000000000000787878746d64584a3a2b1e140c0602000000000000006c6c6c6861584c3e2e1f140c060200000000000000006060605c554c403222150c06020000000000000000005454545049403426180d060200000000000000000000454545413a3125190e06020000000000000000000000353535312a21180f07020000000000000000000000002424242019130d0702000000000000000000000000001313130f0b0805020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a9a9a968f867a6c5e51463c32281e150d07020000009191918d867d716355483d33291f150d070300000000868686827b7266584a3d32281e140c060200000000007c7c7c7871685c4e4033281e140c06020000000000007272726e675e524436291e140c060200000000000000686868645d54483a2c1f140c060200000000000000005e5e5e5a534a3e3022150c06020000000000000000005454545049403426180d0602000000000000000000004a4a4a463f362a1c10070200000000000000000000003d3d3d3932291d1108020000000000000000000000002f2f2f2b241b120903000000000000000000000000002020201c150f090300000000000000000000000000001111110d090603000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c7c7c7871685c51463c332b231b130c060200000000757575716a61554a3f352c241c140c060200000000006d6d6d6962594d42372d241c140c0602000000000000656565615a51453a2f251c140c0602000000000000005d5d5d5952493d32271d140c06020000000000000000555555514a41352a1f150c06020000000000000000004d4d4d4942392d22170d060200000000000000000000454545413a31251a0f070200000000000000000000003d3d3d3932291d1209030000000000000000000000003232322e271e12090300000000000000000000000000262626221b12090300000000000000000000000000001a1a1a160f09030000000000000000000000000000000e0e0e0a060300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d5d5d59524940383029231d17110b06020000000000585858544d443b332b241e18120c06020000000000005252524e473e352d251e18120c0602000000000000004c4c4c4841382f271f18120c06020000000000000000464646423b32292119120c06020000000000000000004040403c352c231b130c0602000000000000000000003a3a3a362f261d150d06020000000000000000000000343434302920170f07020000000000000000000000002e2e2e2a231a11090300000000000000000000000000262626221b12090300000000000000000000000000001d1d1d19120903000000000000000000000000000000141414100903000000000000000000000000000000000b0b0b07030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e3e3e3a332d27221d1915110d0905020000000000003b3b3b37302a241f1a16120e0a060200000000000000373737332c26201b16120e0a060200000000000000003333332f28221c17120e0a06020000000000000000002f2f2f2b241e18130e0a0602000000000000000000002b2b2b27201a140f0a06020000000000000000000000272727231c16100b06020000000000000000000000002323231f18120c0702000000000000000000000000001f1f1f1b140e080300000000000000000000000000001a1a1a160f0903000000000000000000000000000000141414100903000000000000000000000000000000000e0e0e0a03000000000000000000000000000000000008080804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e1e1e1a1714110f0d0b0907050301000000000000001d1d1d191613100e0c0a0806040200000000000000001b1b1b1714110e0c0a0806040200000000000000000019191915120f0c0a080604020000000000000000000017171713100d0a080604020000000000000000000000151515110e0b080604020000000000000000000000001313130f0c09060402000000000000000000000000001111110d0a07040200000000000000000000000000000f0f0f0b0805020000000000000000000000000000000d0d0d090603000000000000000000000000000000000a0a0a0603000000000000000000000000000000000007070703000000000000000000000000000000000000040404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def npC (N : ℕ) : Bool := allL (fun a => allL (fun b => allL (fun c =>
  Nat.beq (nt N a b c) (cond (Nat.ble a 10) (cond (Nat.ble b 13) (cond (Nat.ble c 20) (sumG (nRowW b c) (List.range a)) 0) 0) 0)) (List.range 22)) (List.range 15)) (List.range 12)
def TbOk (N : ℕ) : Prop := ∀ a < 12, ∀ b < 15, ∀ c < 22, nt N a b c = tN a b c
theorem np_ok {N : ℕ} (h : npC N = true) : TbOk N := fun a ha b hb c hc => by
  have := Nat.eq_of_beq_eq_true (allL_ok (allL_ok (allL_ok h a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc))
  rw [this]
  have t : ∀ {m n : ℕ}, m ≤ n → Nat.ble m n = true := fun h => Nat.ble_eq_true_of_le h
  have f : ∀ {m n : ℕ}, ¬ m ≤ n → Nat.ble m n = false := fun h => Bool.eq_false_iff.mpr fun e => h (Nat.le_of_ble_eq_true e)
  unfold tN
  by_cases h1 : a ≤ 10
  · by_cases h2 : b ≤ 13
    · by_cases h3 : c ≤ 20
      · rw [if_pos ⟨h1, h2, h3⟩, t h1, t h2, t h3, nQ_row h1 h2]; rfl
      · rw [if_neg (by omega), t h1, t h2, f h3]; rfl
    · rw [if_neg (by omega), t h1, f h2]; rfl
  · rw [if_neg (by omega), f h1, cond_false]
theorem np : TbOk NP := np_ok (by decide +kernel)
/-! ### Soundness -/
theorem tNQ {a b c : ℕ} (ha : a ≤ 10) (hb : b ≤ 13) (hc : c ≤ 20) : tN a b c = nQ a b c := if_pos ⟨ha, hb, hc⟩

variable {N : ℕ}
theorem eA_eq (T : TbOk N) {i j k : ℕ} (hi : i < 11) (hj : j < 14) (hk : k < 21) :
    eA N i j k = [ps3 tN i j k, ng3 tN i j k, ps3 (fun a b c => tN a b c ^ 2) i j k, ng3 (fun a b c => tN a b c ^ 2) i j k, cA i j k] := by
  have q : (if k = 0 then 12 else 13) ≤ 13 := by split_ifs <;> omega
  unfold eA
  simp only [fn_eq, c0', cble]
  rw [T i (by omega) j (by omega) k (by omega), T i (by omega) j.succ (by omega) k.succ (by omega), T i.succ (by omega) j (by omega) k.succ (by omega),
    T i.succ (by omega) j.succ (by omega) k (by omega), T i (by omega) j (by omega) k.succ (by omega), T i (by omega) j.succ (by omega) k (by omega),
    T i.succ (by omega) j (by omega) k (by omega), T i.succ (by omega) j.succ (by omega) k.succ (by omega), T i (by omega) _ (by omega) 20 (by omega)]
  unfold ps3 ng3 cA
  rw [← tNQ (by omega) (by omega) (by omega), ← tNQ (a := i) (b := if k = 0 then 12 else 13) (c := 20) (by omega) q (by omega)]
  simp only [sq]; rfl
theorem eS_eq (T : TbOk N) {i j k : ℕ} (hi : i < 11) (hj : j < 21) (hk : k < 21) :
    eS N i j k = [ps3 (fun a c d => tN a 13 c * tN a 13 d) i j k, ng3 (fun a c d => tN a 13 c * tN a 13 d) i j k, cS i j k] := by
  have q : ∀ k, (if k = 0 then 12 else 13) ≤ 13 := fun k => by split_ifs <;> omega
  have q1 := q j
  have q2 := q k
  unfold PWL.eS
  simp only [fn_eq, c0', cble]
  rw [T i (by omega) 13 (by omega) j (by omega), T i (by omega) 13 (by omega) j.succ (by omega), T i (by omega) 13 (by omega) k (by omega), T i (by omega) 13 (by omega) k.succ (by omega),
    T i.succ (by omega) 13 (by omega) j (by omega), T i.succ (by omega) 13 (by omega) j.succ (by omega), T i.succ (by omega) 13 (by omega) k (by omega),
    T i.succ (by omega) 13 (by omega) k.succ (by omega), T i (by omega) (if k = 0 then 12 else 13) (by omega) j (by omega), T i (by omega) (if j = 0 then 12 else 13) (by omega) k (by omega)]
  unfold ps3 ng3 cS
  rw [← tNQ (a := i) (b := if k = 0 then 12 else 13) (c := j) (by omega) q2 (by omega), ← tNQ (a := i) (b := if j = 0 then 12 else 13) (c := k) (by omega) q1 (by omega)]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, rfl⟩ <;> simp only
theorem eH_eq (T : TbOk N) {j k : ℕ} (hj : j < 14) (hk : k < 21) :
    eH N j k = [tN 10 j k + tN 10 (j + 1) (k + 1), tN 10 j (k + 1) + tN 10 (j + 1) k, cH j k] := by
  have q : (if k = 0 then 12 else 13) ≤ 13 := by split_ifs <;> omega
  unfold eH
  simp only [c0', cble]
  rw [T 10 (by omega) j (by omega) k (by omega), T 10 (by omega) j.succ (by omega) k.succ (by omega), T 10 (by omega) j (by omega) k.succ (by omega),
    T 10 (by omega) j.succ (by omega) k (by omega), T 10 (by omega) _ (by omega) 20 (by omega)]
  unfold cH
  rw [← tNQ (by omega) (by omega) (by omega), ← tNQ (a := 10) (b := if k = 0 then 12 else 13) (c := 20) (by omega) q (by omega)]
  rfl

theorem sA_ok (T : TbOk N) {x : ℕ} {g : ℕ → ℕ → ℕ → ℕ} (hg : ∀ i j k, i < 11 → j < 14 → k < 21 → nth 0 (eA N i j k) x = g i j k) (a : ℕ) : sw3 x 4 a (tb3 (eA N) 11 14 21) = bN g cA 10 13 20 a := by
  rw [sw3_tb]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have hi := mem_range.mp hi; have hj := mem_range.mp hj; have hk := mem_range.mp hk
  rw [hg i j k hi hj hk, eA_eq T hi hj hk]; rfl
theorem sS_ok (T : TbOk N) {x : ℕ} {g : ℕ → ℕ → ℕ → ℕ} (hg : ∀ i j k, i < 11 → j < 21 → k < 21 → nth 0 (eS N i j k) x = g i j k) (a : ℕ) : sw3 x 2 a (tb3 (eS N) 11 21 21) = bN g cS 10 20 20 a := by
  rw [sw3_tb]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have hi := mem_range.mp hi; have hj := mem_range.mp hj; have hk := mem_range.mp hk
  rw [hg i j k hi hj hk, eS_eq T hi hj hk]; rfl
theorem sH_ok (T : TbOk N) (a : ℕ) : SH a = (P512L.sw2 0 2 a (tb2 (eH N) 14 21) : ℚ) - P512L.sw2 1 2 a (tb2 (eH N) 14 21) := by
  rw [sw2_tb, sw2_tb]
  unfold SH
  push_cast
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [eH_eq T (mem_range.mp hj) (mem_range.mp hk)]
  change _ = ((tN 10 j k + tN 10 (j + 1) (k + 1) : ℕ) : ℚ) * (cH j k : ℚ) ^ a - ((tN 10 j (k + 1) + tN 10 (j + 1) k : ℕ) : ℚ) * (cH j k : ℚ) ^ a
  unfold D2; push_cast; ring

/-- **Moments of the last round** for all owner loads up to 28. -/
theorem num_ok (T : TbOk N) {u v : List ℕ} (h : numC N u v = true) {a : ℕ} (ha : a ≤ 28) : r1 a ≤ ((nth 0 u a : ℕ) : ℚ) / 2 ^ 96 ∧ r2 a ≤ ((nth 0 v a : ℕ) : ℚ) / 2 ^ 96 := by
  unfold numC at h
  simp only [fn_eq, fn1_eq, fn3_eq, fn4_eq] at h
  have hh : ∀ m ≤ 28, SH m = ((nth 0 (halfs (tb2 (eH N) 14 21)) m : ℕ) : ℚ) := fun m hm => by
    have le := Nat.le_of_ble_eq_true (cond_tt (allL_ok h m (List.mem_range.mpr (by omega)))).1
    unfold halfs
    rw [nth_mr (by omega), sH_ok T]
    exact (Nat.cast_sub le).symm
  obtain ⟨-, h⟩ := cond_tt (allL_ok h a (List.mem_range.mpr (by omega)))
  obtain ⟨h1, h2⟩ := cond_tt h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have cv : HH a = (conv (halfs (tb2 (eH N) 14 21)) facs a : ℚ) := by
    unfold conv HH
    rw [sumG_eq, sum_lr]
    push_cast
    refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.mp hm
    rw [hh m (by omega), hh (a - m) (by omega), Nat.choose_eq_factorial_div_factorial (by omega)]
    unfold facs
    rw [nth_mr (i := a) (by omega), nth_mr (i := m) (by omega), nth_mr (i := a.sub m) (by simp only [Nat.sub_eq]; omega)]
    rw [← Nat.cast_mul, ← Nat.cast_mul]; rfl
  rw [sA_ok T (g := ps3 tN) (fun i j k a b c => by rw [eA_eq T a b c]; rfl), sA_ok T (g := ng3 tN) (fun i j k a b c => by rw [eA_eq T a b c]; rfl)] at h1
  rw [sA_ok T (g := ps3 fun a b c => tN a b c ^ 2) (fun i j k a b c => by rw [eA_eq T a b c]; rfl), sA_ok T (g := ng3 fun a b c => tN a b c ^ 2) (fun i j k a b c => by rw [eA_eq T a b c]; rfl),
    sS_ok T (g := ps3 fun a c d => tN a 13 c * tN a 13 d) (fun i j k a b c => by rw [eS_eq T a b c]; rfl),
    sS_ok T (g := ng3 fun a c d => tN a 13 c * tN a 13 d) (fun i j k a b c => by rw [eS_eq T a b c]; rfl)] at h2
  have e1 : S1 a = _ := bx_nat tN cA 10 13 20 a
  have e2 : S2 a = _ := (by unfold S2; push_cast; rfl : S2 a = bx 10 13 20 (fun i j k => ((tN i j k ^ 2 : ℕ) : ℚ)) cA a).trans (bx_nat (fun a b c => tN a b c ^ 2) cA 10 13 20 a)
  have e3 : SS a = _ := (by unfold SS; push_cast; rfl : SS a = bx 10 20 20 (fun i j k => ((tN i 13 j * tN i 13 k : ℕ) : ℚ)) cS a).trans (bx_nat (fun a c d => tN a 13 c * tN a 13 d) cS 10 20 20 a)
  unfold r1 r2
  rw [cv, e1, e2, e3]
  generalize bN (ps3 tN) cA 10 13 20 a = x1 at *
  generalize bN (ng3 tN) cA 10 13 20 a = x2 at *
  generalize bN (ps3 fun a b c => tN a b c ^ 2) cA 10 13 20 a = x3 at *
  generalize bN (ng3 fun a b c => tN a b c ^ 2) cA 10 13 20 a = x4 at *
  generalize bN (ps3 fun a c d => tN a 13 c * tN a 13 d) cS 10 20 20 a = x5 at *
  generalize bN (ng3 fun a c d => tN a 13 c * tN a 13 d) cS 10 20 20 a = x6 at *
  generalize conv (halfs (tb2 (eH N) 14 21)) facs a = y at *
  generalize nth 0 u a = p at *
  generalize nth 0 v a = q at *
  have h1 : 2 ^ 96 * x1 ≤ 2 ^ 96 * x2 + p * (255 * 1020 ^ a) := h1
  have h2 : 2 ^ 96 * (x3 + x5 + 2 * y) ≤ 2 ^ 96 * (x4 + x6) + q * (255 * 1020 * 1020 ^ a) := h2
  have h1 : (2 : ℚ) ^ 96 * x1 ≤ 2 ^ 96 * x2 + p * (255 * 1020 ^ a) := by exact_mod_cast h1
  have h2 : (2 : ℚ) ^ 96 * (x3 + x5 + 2 * y) ≤ 2 ^ 96 * (x4 + x6) + q * (255 * 1020 * 1020 ^ a) := by exact_mod_cast h2
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
noncomputable def chunk (N : ℕ) (u v loads : List ℕ) : Bool :=
  fn4 (tb3 (eA N) 11 14 21) fun A => fn4 (tb3 (eS N) 11 21 21) fun S => fn3 (tb2 (eH N) 14 21) fun H => fn1 (halfs H) fun P => fn1 facs fun F =>
  allL (fun a => fn (Nat.pow 2 96) fun s => fn (Nat.pow 1020 a) fun d =>
    cond (Nat.ble (P512L.sw2 1 2 a H) (P512L.sw2 0 2 a H)) (cond (Nat.ble (Nat.mul s (sw3 0 4 a A)) (Nat.add (Nat.mul s (sw3 1 4 a A)) (Nat.mul (nth 0 u a) (Nat.mul 255 d))))
      (Nat.ble (Nat.mul s (Nat.add (Nat.add (sw3 2 4 a A) (sw3 0 2 a S)) (Nat.mul 2 (conv P F a))))
        (Nat.add (Nat.mul s (Nat.add (sw3 3 4 a A) (sw3 1 2 a S))) (Nat.mul (nth 0 v a) (Nat.mul (Nat.mul 255 1020) d)))) false) false) loads
theorem allL_of {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = true) : allL p l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change cond (p a) (allL p l) false = true
    rw [h a (by simp),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl
theorem checked : numC NP Window.coeff1 Window.coeff2 = true := by
  have chk : ∀ i < 4, chunk NP Window.coeff1 Window.coeff2
      ((List.range (min 8 (29-8*i))).map (fun j => 8*i+j)) = true := by
    intro i hi
    interval_cases i <;> decide +kernel
  unfold numC
  unfold chunk at chk
  simp only [fn_eq,fn1_eq,fn3_eq,fn4_eq] at chk ⊢
  apply allL_of
  intro a ha
  have ha := List.mem_range.mp ha
  exact allL_ok (chk (a/8) (by omega)) a (List.mem_map.mpr ⟨a%8,List.mem_range.mpr (by omega),by omega⟩)

end Pair54.Local11.End15
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
namespace Pair54.Local11
open P512S (Owner Leaf shift clA nx1 L16 Own1)
open P512L (ownT ownT_inj lastO)
open PWS (Wd frc frZ dig valP pairRound)
open ShrincsGolfCandidate.CodeW Finset Row
noncomputable section
variable {U q n : ℕ}

def rank15 (j : Fin 15) (lo : 2 ≤ j.val) (hi : j.val < 14) : Wd ≃ Slot j :=
  let e := finCongr (show 255 = if j.val < 2 then 512 else 255 by rw [if_neg (by omega)])
  let z : Fin (if j.val < 14 then 1 else 4) := ⟨0,by split <;> decide⟩
  ⟨fun k => (z,e k),fun a => e.symm a.2, e.left_inv, fun a => by
    refine Prod.ext (Fin.ext ?_) (e.right_inv _)
    change 0 = a.1.val
    have := a.1.isLt
    have hh : (if j.val < 14 then 1 else 4) = 1 := if_pos hi
    omega⟩

theorem digit15 (s : Bool) (j : Fin 15) (lo : 2 ≤ j.val) (hi : j.val < 14)
    (w : Wd) (d : Fin 3) : dig w d = digit U s j (rank15 j lo hi w) d := by
  refine (PWF.W2_dg w d).trans (((PWF.mid_r lo hi).2.2 w d).symm.trans ?_)
  unfold digit book
  rw [if_neg (show j.val ≠ 0 by omega), if_neg (show j.val ≠ 1 by omega), if_pos hi]
  rfl

end
end Pair54.Local11
