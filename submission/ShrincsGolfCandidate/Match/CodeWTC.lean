-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairLastReal
import ShrincsGolfCandidate.Match.CodeWBase
import ShrincsGolfCandidate.Match.CodeWTA
import ShrincsGolfCandidate.S2795.PairLastNum
set_option Elab.async false
/-! # Weighted middle code: last round, different leaves (`CodeWTC.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PairDef.lean` -/
section
/-!
# Two parted targets in one middle round: definitions shared by the model proof and the kernel program (`Def.lean`)

`I` indexes the `q` signatures. State of a target: `a` signatures with its owner, `b` more in its group, `h` more with its last leaf.
-/
namespace PWS
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mom mom_split mom_succ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open Finset

section
attribute [local instance 10] Classical.propDecidable

variable {I : Type} [Fintype I] [DecidableEq I]

/-- One middle round for two targets with different owners: mean over the signatures and over the leaf of `t`, sum over the leaf of `t'`.
`Φ` is the value of the later rounds. -/
noncomputable def pairRound (Φ : (I → Owner) → Owner → Owner → ℚ) (p : I → Owner) (t t' : Owner) : ℚ :=
  umean (I → Leaf) fun r => umean (I → Wd) fun v => umean Leaf fun l => ∑ m : Leaf,
    frc p t l r v * frc p t' m r v * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m)

/-- Local law of one target: `x` hits at its leaf. -/
def K1OK (q : ℕ) (K1 : ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf) (x : ℕ), Fintype.card Z ≤ q → x ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x then frZ M l r v else 0) ≤
      K1 M.card (Fintype.card Z - M.card) x

/-- Local law of one target at `l`: `x` hits at `l` and `y` hits at another leaf `m`, which parts from `l` at level `d`. -/
def KDOK (q : ℕ) (KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : Leaf) (x y : ℕ), l ≠ m → Fintype.card Z ≤ q → x + y ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
      if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then frZ M l r v else 0) ≤
      KD (dvl l m) M.card (Fintype.card Z - M.card) x y

/-! ### One-target sums -/

end
end PWS
end

/-! ### `S2795/PairLastDef.lean` -/
section
/-!
# The last round of the few-time layer: 4 leaves, code (9,12,17)/17 with the guard (`LDef.lean`)

`cL p t h` is the share of the last round's targets (4 leaves, 143 words) at owner `t` that the signatures with owner `t` cover. `LReal.lean` links it to
`coveredLast` of `Cover.lean`. All owner loads are read from three maxima (`U`): a word is covered exactly if each digit is below its maximum (`meet_iff`).
-/
namespace PWL
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_sib mean_sq meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT sum_if t1 t2 t3 tN tNQ tN_U u0 u0_le u1 u1_le u2 u2_le u_sib w14 NP SigL cnt eA eH eS ex3 lu lv mean3 mean_all mean_ind mean_prod mean_two npC numC num_ck
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mean_prod mean_two mom mom_split mom_succ nQ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PWS
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_congr umean_mul_left umean_mul_right umean_sum)
open ShrincsGolfCandidate.CodeW (agr digitsOf cap words words_spec words_length)
open Finset

abbrev SigL := Fin 4 × Fin 255
/-- Digit `d` of word `k`. -/
def dg (k : Fin 255) (d : ℕ) : ℕ := (digitsOf 14 k.val).getD d 0
/-- Signature `y` with the target's owner gives what target `x` needs at level `d` (2 is the guard): `meets` or `leafSent` of `Cover.lean`. -/
def meetL (d : ℕ) (x y : SigL) : Prop :=
  (agr 2 d x.1.val y.1.val ∧ (¬ agr 2 (d + 1) x.1.val y.1.val ∨ dg x.2 d ≤ dg y.2 d)) ∨ d = 2 ∧ dg x.2 2 = 0 ∧ agr 2 1 x.1.val y.1.val ∧ dg y.2 1 = ShrincsGolfCandidate.CodeW.cap 14 1

variable {I : Type} [Fintype I] [DecidableEq I]
section
attribute [local instance 10] Classical.propDecidable
/-- **The last-round value**: covered share at owner `t`; `p` are the owners of the signatures, `h` their last leaves and words. -/
noncomputable def cL (p : I → Owner) (t : Owner) (h : I → SigL) : ℚ := umean SigL fun x => if ∀ d < 3, ∃ i, p i = t ∧ meetL d x (h i) then 1 else 0
end
/-- **`Φ` after the middle rounds** (`midV cL 0` of `R0Chain.lean`). -/
noncomputable def lastP (p : I → Owner) (t t' : Owner) : ℚ := umean (I → SigL) fun h => cL p t h * cL p t' h

/-! ### Words -/
theorem dg_spec (k : Fin 255) : dg k 0 ≤ 9 ∧ dg k 1 ≤ 12 ∧ dg k 2 ≤ 17 ∧ dg k 0 + dg k 1 + dg k 2 = 17 := by
  revert k; unfold dg; decide +kernel

/-- Words with digits below `a`, `b`, `c`. -/
def nQ (a b c : ℕ) : ℕ := ∑ k : Fin 255, if dg k 0 < a ∧ dg k 1 < b ∧ dg k 2 < c then 1 else 0

/-- Largest level-0 digit plus one that `y` gives to targets at leaf `l`; same for level 1 and the guard. -/
def u0 (l : Fin 4) (y : SigL) : ℕ := if l.val / 2 = y.1.val / 2 then dg y.2 0 + 1 else 10
def u1 (l : Fin 4) (y : SigL) : ℕ := if l = y.1 then dg y.2 1 + 1 else if l.val / 2 = y.1.val / 2 then 13 else 0
def u2 (l : Fin 4) (y : SigL) : ℕ := if l = y.1 then dg y.2 2 + 1 else if l.val / 2 = y.1.val / 2 ∧ dg y.2 1 = 12 then 1 else 0

theorem meet_iff (l : Fin 4) (k : Fin 255) (y : SigL) : (meetL 0 (l, k) y ↔ dg k 0 < u0 l y) ∧ (meetL 1 (l, k) y ↔ dg k 1 < u1 l y) ∧ (meetL 2 (l, k) y ↔ dg k 2 < u2 l y) := by
  obtain ⟨m, v⟩ := y
  obtain ⟨a1, a2, a3, a4⟩ := dg_spec k
  obtain ⟨b1, b2, b3, b4⟩ := dg_spec v
  have hl := l.isLt
  have hm := m.isLt
  have c : ShrincsGolfCandidate.CodeW.cap 14 1 = 12 := by decide
  unfold meetL agr u0 u1 u2
  simp only [c, Fin.ext_iff]
  norm_num
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- The three maxima over the signatures `M`. -/
def U0 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u0 l (h i)
def U1 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u1 l (h i)
def U2 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u2 l (h i)
/-- Covered words at leaf `l`. -/
def nU (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := nQ (U0 M h l) (U1 M h l) (U2 M h l)

theorem cL_eq (p : I → Owner) (t : Owner) (h : I → SigL) : cL p t h = (∑ l, (nU (clA p t) h l : ℚ)) / 1020 := by
  have e : ∀ l k, (∀ d < 3, ∃ i, p i = t ∧ meetL d (l, k) (h i)) ↔ dg k 0 < U0 (clA p t) h l ∧ dg k 1 < U1 (clA p t) h l ∧ dg k 2 < U2 (clA p t) h l := fun l k => by
    unfold U0 U1 U2
    simp only [Finset.lt_sup_iff, clA, mem_filter, mem_univ, true_and]
    simp only [← (meet_iff l k _).1, ← (meet_iff l k _).2.1, ← (meet_iff l k _).2.2]
    constructor
    · exact fun H => ⟨H 0 (by omega), H 1 (by omega), H 2 (by omega)⟩
    · rintro ⟨a, b, c⟩ d hd
      have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl | rfl
      exacts [a, b, c]
  unfold cL umean nU nQ
  simp only [Fintype.sum_prod_type, e, Fintype.card_prod, Fintype.card_fin]
  norm_num
end PWL
end

/-! ### `S2795/PairLastLaw.lean` -/
section
/-!
# Moments of the last round as signed sums of powers (`LLaw.lean`)

A function of the maxima is a signed sum of "every signature is at most `(a, b, c)`" (`tel3`); the mean of such an event is a power (`mean_all`).
-/
set_option linter.unusedSectionVars false
namespace PWL
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_sib mean_sq meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT sum_if t1 t2 t3 tN tNQ tN_U u0 u0_le u1 u1_le u2 u2_le u_sib w14 NP SigL cnt eA eH eS ex3 lu lv mean3 mean_all mean_ind mean_prod mean_two npC numC num_ck
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mean_prod mean_two mom mom_split mom_succ nQ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PWS
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_congr umean_mul_left umean_mul_right umean_sum)
open Finset

/-! ### Signed sums -/

/-! ### Means -/
variable {I : Type} [Fintype I] [DecidableEq I]
theorem mean_prod (φ : I → SigL → ℚ) : umean (I → SigL) (fun h => ∏ i, φ i (h i)) = ∏ i, umean SigL (φ i) := by
  unfold umean
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_fun, prod_const, card_univ]
  push_cast; rfl
def cnt (Q : SigL → Prop) [DecidablePred Q] : ℕ := ∑ y, if Q y then 1 else 0
theorem mean_ind (Q : SigL → Prop) [DecidablePred Q] : umean SigL (fun y => if Q y then 1 else 0) = (cnt Q : ℚ) / 1020 := by
  unfold umean cnt; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; norm_num
theorem mean_all (M : Finset I) (Q : SigL → Prop) [DecidablePred Q] : umean (I → SigL) (fun h => if ∀ i ∈ M, Q (h i) then 1 else 0) = ((cnt Q : ℚ) / 1020) ^ M.card := by
  have e : ∀ h : I → SigL, (if ∀ i ∈ M, Q (h i) then (1 : ℚ) else 0) = ∏ i, if i ∈ M then (if Q (h i) then 1 else 0) else 1 := fun h => by
    rw [prod_ite_mem, univ_inter, prod_ite_zero, prod_const_one]; congr
  simp only [e]
  rw [mean_prod fun i y => if i ∈ M then (if Q y then 1 else 0) else 1]
  have : ∀ i, umean SigL (fun y => if i ∈ M then (if Q y then (1 : ℚ) else 0) else 1) = if i ∈ M then (cnt Q : ℚ) / 1020 else 1 := fun i => by
    split_ifs
    · exact mean_ind Q
    · exact umean_const _ _
  simp only [this]
  rw [prod_ite_mem, univ_inter, prod_const]
theorem mean_two {M M' : Finset I} (d : Disjoint M M') (Q Q' : SigL → Prop) [DecidablePred Q] [DecidablePred Q'] :
    umean (I → SigL) (fun h => (if ∀ i ∈ M, Q (h i) then 1 else 0) * if ∀ i ∈ M', Q' (h i) then 1 else 0) = ((cnt Q : ℚ) / 1020) ^ M.card * ((cnt Q' : ℚ) / 1020) ^ M'.card := by
  have e : ∀ h : I → SigL, ((if ∀ i ∈ M, Q (h i) then (1 : ℚ) else 0) * if ∀ i ∈ M', Q' (h i) then 1 else 0) =
      ∏ i, (if i ∈ M then (if Q (h i) then 1 else 0) else 1) * if i ∈ M' then (if Q' (h i) then 1 else 0) else 1 := fun h => by
    rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_ite_zero, prod_const_one, prod_ite_mem, univ_inter, prod_ite_zero, prod_const_one]; congr
  simp only [e]
  rw [mean_prod fun i y => (if i ∈ M then (if Q y then 1 else 0) else 1) * if i ∈ M' then (if Q' y then 1 else 0) else 1]
  have : ∀ i, umean SigL (fun y => (if i ∈ M then (if Q y then (1 : ℚ) else 0) else 1) * if i ∈ M' then (if Q' y then 1 else 0) else 1) =
      (if i ∈ M then (cnt Q : ℚ) / 1020 else 1) * if i ∈ M' then (cnt Q' : ℚ) / 1020 else 1 := fun i => by
    by_cases a : i ∈ M
    · have b : i ∉ M' := disjoint_left.mp d a
      simp only [a, b, if_true, if_false, mul_one]; exact mean_ind Q
    · by_cases b : i ∈ M'
      · simp only [a, b, if_true, if_false, one_mul]; exact mean_ind Q'
      · simp only [a, b, if_false, one_mul]; exact umean_const _ _
  simp only [this]
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_ite_mem, univ_inter, prod_const]

/-! ### Counts of signatures -/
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
  unfold cnt cA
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
  unfold cnt cS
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
  unfold cnt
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
end PWL
end

/-! ### `S2795/PairLastMom.lean` -/
section
/-! First and second moment of the last-round value for `a` signatures of one owner (`LMom.lean`). -/
set_option linter.unusedSectionVars false
namespace PWL
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_sib mean_sq meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT sum_if t1 t2 t3 tN tNQ tN_U u0 u0_le u1 u1_le u2 u2_le u_sib w14 NP SigL cnt eA eH eS ex3 lu lv mean3 mean_all mean_ind mean_prod mean_two npC numC num_ck
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mean_prod mean_two mom mom_split mom_succ nQ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PWS
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_congr umean_mul_left umean_mul_right umean_sum umean_nonneg)
open Finset

/-- `nQ`, cut off outside the box of the maxima. -/
def tN (a b c : ℕ) : ℕ := if a ≤ 10 ∧ b ≤ 13 ∧ c ≤ 20 then nQ a b c else 0
def S1 : ℕ → ℚ := bx 10 13 20 (fun a b c => tN a b c) cA
def S2 : ℕ → ℚ := bx 10 13 20 (fun a b c => (tN a b c : ℚ) ^ 2) cA
def SS : ℕ → ℚ := bx 10 20 20 (fun a c d => (tN a 13 c : ℚ) * tN a 13 d) cS
def SH (a : ℕ) : ℚ := ∑ j ∈ range 14, ∑ k ∈ range 21, D2 (fun b c => (tN 10 b c : ℚ)) j k * (cH j k : ℚ) ^ a
def HH (a : ℕ) : ℚ := ∑ m ∈ range (a + 1), SH m * SH (a - m) * (a.choose m : ℚ)

variable {I : Type} [Fintype I] [DecidableEq I] (M : Finset I)
theorem U0_le (h l) : U0 M h l ≤ 10 := Finset.sup_le fun _ _ => u0_le _ _
theorem U1_le (h l) : U1 M h l ≤ 13 := Finset.sup_le fun _ _ => u1_le _ _
theorem U2_le (h l) : U2 M h l ≤ 20 := Finset.sup_le fun _ _ => u2_le _ _
theorem tN_U (h l) : tN (U0 M h l) (U1 M h l) (U2 M h l) = nU M h l := if_pos ⟨U0_le M h l, U1_le M h l, U2_le M h l⟩

theorem ex3 (f : ℕ → ℕ → ℕ → ℚ) {n1 n2 n3 : ℕ} {v0 v1 v2 : SigL → ℕ} (b0 : ∀ y, v0 y ≤ n1) (b1 : ∀ y, v1 y ≤ n2) (b2 : ∀ y, v2 y ≤ n3) (h1 : ∀ y z, f (n1 + 1) y z = 0)
    (h2 : ∀ x z, f x (n2 + 1) z = 0) (h3 : ∀ x y, f x y (n3 + 1) = 0) (h : I → SigL) :
    f (M.sup fun i => v0 (h i)) (M.sup fun i => v1 (h i)) (M.sup fun i => v2 (h i)) =
      ∑ i ∈ range (n1 + 1), ∑ j ∈ range (n2 + 1), ∑ k ∈ range (n3 + 1), D3 f i j k * if ∀ x ∈ M, v0 (h x) ≤ i ∧ v1 (h x) ≤ j ∧ v2 (h x) ≤ k then 1 else 0 := by
  rw [tel3 f (Finset.sup_le fun _ _ => b0 _) (Finset.sup_le fun _ _ => b1 _) (Finset.sup_le fun _ _ => b2 _) h1 h2 h3]
  simp only [Finset.sup_le_iff, ← forall_and]
theorem mean3 (f : ℕ → ℕ → ℕ → ℚ) {n1 n2 n3 : ℕ} {v0 v1 v2 : SigL → ℕ} (b0 : ∀ y, v0 y ≤ n1) (b1 : ∀ y, v1 y ≤ n2) (b2 : ∀ y, v2 y ≤ n3) (h1 : ∀ y z, f (n1 + 1) y z = 0)
    (h2 : ∀ x z, f x (n2 + 1) z = 0) (h3 : ∀ x y, f x y (n3 + 1) = 0) {c : ℕ → ℕ → ℕ → ℕ} (hc : ∀ i j k, cnt (fun y => v0 y ≤ i ∧ v1 y ≤ j ∧ v2 y ≤ k) = c i j k) :
    umean (I → SigL) (fun h => f (M.sup fun i => v0 (h i)) (M.sup fun i => v1 (h i)) (M.sup fun i => v2 (h i))) = bx n1 n2 n3 f c M.card / 1020 ^ M.card := by
  simp only [ex3 M f b0 b1 b2 h1 h2 h3, umean_sum, umean_mul_left]
  unfold bx
  simp only [sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mean_all M fun y => v0 y ≤ i ∧ v1 y ≤ j ∧ v2 y ≤ k, hc, div_pow, mul_div_assoc]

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

/-- **Same owner.** -/
theorem lastP_same (p : I → Owner) (t : Owner) : lastP p t t = r2 (sA p t) := by
  unfold lastP sA
  have e : ∀ h, cL p t h * cL p t h = (∑ l, ∑ m, (nU (clA p t) h l : ℚ) * nU (clA p t) h m) * (1 / 1020 ^ 2) := fun h => by
    rw [cL_eq, ← Finset.sum_mul_sum]; ring
  simp only [e, umean_mul_right, umean_sum]
  have q : ∀ l, ∑ m, umean (I → SigL) (fun h => (nU (clA p t) h l : ℚ) * nU (clA p t) h m) = (S2 (clA p t).card + SS (clA p t).card + 2 * HH (clA p t).card) / 1020 ^ (clA p t).card := fun l => by
    rw [Fin.sum_univ_four]
    have s := mean_sib (clA p t) l
    have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl with rfl | rfl | rfl | rfl
    · change umean (I → SigL) (fun h => (nU (clA p t) h 0 : ℚ) * nU (clA p t) h 1) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (I → SigL) (fun h => (nU (clA p t) h 1 : ℚ) * nU (clA p t) h 0) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (I → SigL) (fun h => (nU (clA p t) h 2 : ℚ) * nU (clA p t) h 3) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (I → SigL) (fun h => (nU (clA p t) h 3 : ℚ) * nU (clA p t) h 2) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
  simp only [q, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold r2
  have n : (1020 : ℚ) ^ (clA p t).card ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem r1_eq (p : I → Owner) (t : Owner) : r1 (sA p t) = umean (I → SigL) fun h => cL p t h := by
  simp only [cL_eq, div_eq_mul_inv (∑ _, _), umean_mul_right, umean_sum, mean_n, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold r1 sA
  have n : (1020 : ℚ) ^ (clA p t).card ≠ 0 := by positivity
  push_cast
  field_simp
  ring
theorem r1_nn (p : I → Owner) (t : Owner) : 0 ≤ r1 (sA p t) := by
  rw [r1_eq]; simp only [cL_eq]; exact umean_nonneg fun h => by positivity
/-- **Different owners** are independent. -/
theorem lastP_diff (p : I → Owner) {t t' : Owner} (ht : t ≠ t') : lastP p t t' = r1 (sA p t) * r1 (sA p t') := by
  have d := dA p ht
  have q : ∀ l m, umean (I → SigL) (fun h => (nU (clA p t) h l : ℚ) * nU (clA p t') h m) = S1 (sA p t) / 1020 ^ sA p t * (S1 (sA p t') / 1020 ^ sA p t') := fun l m => by
    have ex : ∀ (M : Finset I) h l, (nU M h l : ℚ) = ∑ i ∈ range 11, ∑ j ∈ range 14, ∑ k ∈ range 21, D3 (fun a b c => (tN a b c : ℚ)) i j k *
        if ∀ x ∈ M, u0 l (h x) ≤ i ∧ u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k then 1 else 0 := fun M h l => by
      rw [← tN_U]
      exact ex3 M (fun a b c => (tN a b c : ℚ)) (u0_le l) (u1_le l) (u2_le l) (fun _ _ => by simp [t1]) (fun _ _ => by simp [t2]) (fun _ _ => by simp [t3]) h
    have sw : ∀ (A B : ℕ → ℕ → ℕ → ℚ), (∑ i ∈ range 11, ∑ j ∈ range 14, ∑ k ∈ range 21, A i j k) * (∑ i ∈ range 11, ∑ j ∈ range 14, ∑ k ∈ range 21, B i j k) =
        ∑ i ∈ range 11, ∑ j ∈ range 14, ∑ k ∈ range 21, ∑ i' ∈ range 11, ∑ j' ∈ range 14, ∑ k' ∈ range 21, A i j k * B i' j' k' := fun A B => by
      simp only [sum_mul]; simp only [mul_sum]
    simp only [ex, sw, umean_sum]
    unfold S1 bx
    simp only [sum_div, sw]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => sum_congr rfl fun k' _ => ?_
    generalize D3 (fun a b c => (tN a b c : ℚ)) i j k = x
    generalize D3 (fun a b c => (tN a b c : ℚ)) i' j' k' = y
    have e : ∀ h : I → SigL, x * (if ∀ z ∈ clA p t, u0 l (h z) ≤ i ∧ u1 l (h z) ≤ j ∧ u2 l (h z) ≤ k then (1 : ℚ) else 0) *
        (y * if ∀ z ∈ clA p t', u0 m (h z) ≤ i' ∧ u1 m (h z) ≤ j' ∧ u2 m (h z) ≤ k' then 1 else 0) = x * y *
        ((if ∀ z ∈ clA p t, u0 l (h z) ≤ i ∧ u1 l (h z) ≤ j ∧ u2 l (h z) ≤ k then (1 : ℚ) else 0) *
          if ∀ z ∈ clA p t', u0 m (h z) ≤ i' ∧ u1 m (h z) ≤ j' ∧ u2 m (h z) ≤ k' then 1 else 0) := fun h => by ring
    simp only [e, umean_mul_left]
    rw [mean_two d (fun y => u0 l y ≤ i ∧ u1 l y ≤ j ∧ u2 l y ≤ k) fun y => u0 m y ≤ i' ∧ u1 m y ≤ j' ∧ u2 m y ≤ k', cnt_A, cnt_A, div_pow, div_pow]
    unfold sA
    ring
  unfold lastP
  have e : ∀ h, cL p t h * cL p t' h = (∑ l, ∑ m, (nU (clA p t) h l : ℚ) * nU (clA p t') h m) * (1 / 1020 ^ 2) := fun h => by
    rw [cL_eq, cL_eq, ← Finset.sum_mul_sum]; ring
  simp only [e, umean_mul_right, umean_sum, q, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold r1
  have n : (1020 : ℚ) ^ sA p t ≠ 0 := by positivity
  have n' : (1020 : ℚ) ^ sA p t' ≠ 0 := by positivity
  push_cast
  field_simp
  ring
end PWL
end

/-! ### `S2795/PairD0a.lean` -/
section
/-! Basic steps of the program. -/
set_option exponentiation.threshold 1000
set_option linter.unusedVariables false
namespace PWS
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mom mom_split mom_succ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PD0
open PDW
open P512
open PW
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_mul pack_sum)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map mp mp_eq cond_ble forceL_eq)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_sum)
open Finset

/-! ### Powers -/

/-! ### Roots -/

/-! ### Closed rows -/

/-! ### The law with one leaf -/

section
attribute [local instance 10] Classical.propDecidable
/-- The law with two leaves gives the law with one. -/
theorem k1_sum {q : ℕ} {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (h : KDOK q KD) : K1OK q fun a b x => ∑ y ∈ range (a + b - x + 1), KD 0 a b x y := by
  intro Z _ _ M l x hZ hx
  obtain ⟨m, hm, hd⟩ := far l
  have hM : M.card + (Fintype.card Z - M.card) = Fintype.card Z := Nat.add_sub_cancel' (card_le_univ M)
  simp only [hM]
  have c : ∀ y ∈ range (Fintype.card Z - x + 1), _ := fun y hy => h Z M l m x y hm hZ (by rw [mem_range] at hy; omega)
  rw [hd] at c
  refine le_trans ?_ (sum_le_sum c)
  rw [← umean_sum]
  refine umean_mono fun r => ?_
  rw [← umean_sum]
  refine umean_mono fun v => ?_
  split_ifs with hc
  · have hd : Disjoint (univ.filter fun i => r i = l) (univ.filter fun i => r i = m) :=
      disjoint_filter.mpr fun i _ h1 h2 => hm (h1.symm.trans h2)
    have hy : (univ.filter fun i => r i = l).card + (univ.filter fun i => r i = m).card ≤ Fintype.card Z := by
      rw [← card_union_of_disjoint hd]; exact card_le_univ _
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun y => if (univ.filter fun i => r i = l).card = x ∧
      (univ.filter fun i => r i = m).card = y then frZ M l r v else 0) (fun y _ => ?_) (mem_range.mpr (show (univ.filter fun i => r i = m).card < _ by omega)))
    · exact (if_pos ⟨hc, rfl⟩).symm
    · split_ifs; exacts [frZ_nonneg _ _ _ _, le_rfl]
  · exact sum_nonneg fun y _ => by split_ifs; exacts [frZ_nonneg _ _ _ _, le_rfl]
end
end PWS
end

/-! ### `S2795/PairTgt.lean` -/
section
/-! One target: the local laws on the full signature space, the bound `alK`. -/
namespace PWS
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mom mom_split mom_succ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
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

theorem gU_dep (p : I → Owner) (t : Owner) (l m : Leaf) (κ : ℚ) (X : ℕ) : Dep (clG p t) (gU p t l m κ X) := fun r r' h => by
  unfold gU; rw [hc_dep _ l r r' h, hc_dep _ m r r' h, pr_dep p t l r r' h]
theorem gU_nonneg (p : I → Owner) (t : Owner) (l m : Leaf) {κ : ℚ} (k : 0 ≤ κ) (X : ℕ) (r : I → Leaf) : 0 ≤ gU p t l m κ X r := by
  unfold gU; have := pr_nonneg p t l r; split_ifs <;> positivity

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
end PWS
end

/-! ### `S2795/PairTwo.lean` -/
section
/-! Two targets with different last leaves: the leaf pair `l ≠ m` and the merge at `l`. -/
namespace PWS
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mom mom_split mom_succ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem expand (p : I → Owner) (t : Owner) (l m : Leaf) (κ : ℚ) (F : Tab) (q n : ℕ) (r : I → Leaf) :
    pr p t l r * κ ^ hc (clL p t) m r * cap q F (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) n =
      ∑ z ∈ range ((clG p t).card + 1) ×ˢ range (sH p t + 1), gU p t l m κ z.1 r * gV p t l m κ z.2 r * cap q F z.1 z.2 n := by
  rw [sum_eq_single (hc (clG p t) l r, hc (clL p t \ clG p t) l r)]
  · simp only [gU, gV, if_true]; rw [hc_L, pow_add]; ring
  · rintro ⟨X, J⟩ _ hn
    by_cases h1 : hc (clG p t) l r = X
    · by_cases h2 : hc (clL p t \ clG p t) l r = J
      · exact absurd (by rw [h1, h2]) hn
      · simp [gV, h2]
    · simp [gU, h1]
  · intro hn
    refine absurd (mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩) hn
    · have := hc_le (clG p t) l r; simp only; omega
    · have := hc_le (clL p t \ clG p t) l r; rw [card_H] at this; simp only; omega

/-- **Different leaves.** -/
theorem cross {q : ℕ} (hI : Fintype.card I = q) {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hD : KDOK q KD) (p : I → Owner) {t t' : Owner}
    (ht : t.2.2 ≠ t'.2.2) {l m : Leaf} (h : l ≠ m) {κ : ℚ} {F : Tab} (T : TabOk q κ F) :
    umean (I → Leaf) (fun r => pr p t l r * pr p t' m r *
      (F (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) *
        F (hc (clG p t') m r) (hc (clL p t' \ clG p t') m r) (hc (clL p t')ᶜ m r))) ≤
      alK KD κ F q (dvl l m) (sA p t) (sB p t) (sH p t) * alK KD κ F q (dvl l m) (sA p t') (sB p t') (sH p t') := by
  have k0 : 0 ≤ κ := zero_le_one.trans T.k1
  set C := clC p t t' with hCd
  have side : ∀ (t t' : Owner), t.2.2 ≠ t'.2.2 → ∀ (l : Leaf) (r : I → Leaf),
      0 ≤ F (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) ∧
      F (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) ≤
        κ ^ hc (clL p t') l r * cap q F (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clC p t t') l r) := fun t t' ht l r => by
    have b1 := hc_L p t l r
    have b2 := hc_le (clL p t) l r
    have b3 := hc_le (clL p t)ᶜ l r
    rw [card_compl, hI] at b3
    have b4 : (clL p t).card ≤ q := hI ▸ card_le_univ _
    refine ⟨T.nn _ _ _ (by omega), ?_⟩
    have := cap_add T (X := hc (clG p t) l r) (J := hc (clL p t \ clG p t) l r) (by omega) (hc (clC p t t') l r) (hc (clL p t') l r)
    rw [← hc_union (dCL p t t'), ← compl_L p ht] at this
    refine le_trans (le_of_eq ?_) this
    unfold cap; rw [min_eq_left (by omega)]
  let R : Owner → Finset (ℕ × ℕ) := fun t => range ((clG p t).card + 1) ×ˢ range (sH p t + 1)
  let c : Leaf → ℕ × ℕ → (I → Leaf) → ℚ := fun l z r => cap q F z.1 z.2 (hc C l r)
  have Rq : ∀ t, ∀ z ∈ R t, z.1 + z.2 ≤ q := fun t z hz => by
    have b4 : (clL p t).card ≤ q := hI ▸ card_le_univ _
    have := card_L p t; have := card_G p t
    obtain ⟨h1, h2⟩ := mem_product.mp hz
    have := mem_range.mp h1; have := mem_range.mp h2; omega
  let Tm : Owner → Leaf → Leaf → ℕ × ℕ → ℚ := fun t l m z =>
    umean (I → Leaf) (gU p t l m κ z.1) * umean (I → Leaf) (gV p t l m κ z.2) * umean (I → Leaf) (c l z)
  have s1 : ∑ z ∈ R t, Tm t l m z ≤ alK KD κ F q (dvl l m) (sA p t) (sB p t) (sH p t) := by
    simp only [R, sum_product]
    exact one hI hD p t h T (C := C) (by rw [compl_L p ht]; exact subset_union_left)
  have s2 : ∑ z ∈ R t', Tm t' m l z ≤ alK KD κ F q (dvl l m) (sA p t') (sB p t') (sH p t') := by
    simp only [R, sum_product]
    rw [dvl_comm]
    exact one hI hD p t' h.symm T (C := C) (by rw [compl_L p ht.symm, hCd, clC_comm]; exact subset_union_left)
  have T0 : ∀ t l m, ∀ z ∈ R t, 0 ≤ Tm t l m z := fun t l m z hz =>
    mul_nonneg (mul_nonneg (umean_nonneg fun r => gU_nonneg p t l m k0 _ r) (umean_nonneg fun r => gV_nonneg p t l m k0 _ r))
      (umean_nonneg fun r => cap_nonneg T (Rq t z hz) _)
  refine le_trans ?_ (mul_le_mul s1 s2 (sum_nonneg (T0 _ _ _)) ((sum_nonneg (T0 _ _ _)).trans s1))
  calc _ ≤ umean (I → Leaf) (fun r => ∑ z ∈ R t, ∑ w ∈ R t', gU p t l m κ z.1 r * gV p t l m κ z.2 r * c l z r *
          (gU p t' m l κ w.1 r * gV p t' m l κ w.2 r * c m w r)) := umean_mono fun r => by
        obtain ⟨p1, u1⟩ := side t t' ht l r
        obtain ⟨p2, u2⟩ := side t' t ht.symm m r
        rw [← sum_mul_sum, ← expand, ← expand]
        rw [clC_comm p t' t] at u2
        have := mul_le_mul u1 u2 p2 (p1.trans u1)
        calc _ ≤ _ := mul_le_mul_of_nonneg_left this (mul_nonneg (pr_nonneg _ _ _ _) (pr_nonneg _ _ _ _))
          _ = _ := by ring
    _ = ∑ z ∈ R t, ∑ w ∈ R t', umean (I → Leaf) (fun r => gU p t l m κ z.1 r * gV p t l m κ z.2 r * c l z r *
          (gU p t' m l κ w.1 r * gV p t' m l κ w.2 r * c m w r)) := by
        rw [umean_sum]; exact sum_congr rfl fun z _ => umean_sum _ _
    _ ≤ _ := by
        rw [sum_mul_sum]
        refine sum_le_sum fun z hz => sum_le_sum fun w hw => ?_
        have d1 : ∀ t : Owner, Disjoint (clG p t) (clL p t \ clG p t) := fun t => disjoint_sdiff
        have e1 := union_sdiff_of_subset (clG_sub p t)
        have e2 := union_sdiff_of_subset (clG_sub p t')
        have D1 := (gU_dep p t l m κ z.1).mul (gV_dep p t l m κ z.2)
        have D2 := (gU_dep p t' m l κ w.1).mul (gV_dep p t' m l κ w.2)
        rw [e1] at D1; rw [e2] at D2
        have D3 : Dep C fun r => c l z r * c m w r := fun r r' h => by
          simp only [c]; rw [hc_dep C l r r' h, hc_dep C m r r' h]
        calc _ = umean (I → Leaf) (fun r => gU p t l m κ z.1 r * gV p t l m κ z.2 r * (gU p t' m l κ w.1 r * gV p t' m l κ w.2 r) *
              (c l z r * c m w r)) := umean_congr fun r => by ring
          _ = umean (I → Leaf) (gU p t l m κ z.1) * umean (I → Leaf) (gV p t l m κ z.2) *
              (umean (I → Leaf) (gU p t' m l κ w.1) * umean (I → Leaf) (gV p t' m l κ w.2)) *
              umean (I → Leaf) (fun r => c l z r * c m w r) := by
              rw [indep (D1.mul D2) D3 disjoint_compl_right, indep D1 D2 (dL p ht), indep (gU_dep _ _ _ _ _ _) (gV_dep _ _ _ _ _ _) (d1 t),
                indep (gU_dep _ _ _ _ _ _) (gV_dep _ _ _ _ _ _) (d1 t')]
          _ ≤ umean (I → Leaf) (gU p t l m κ z.1) * umean (I → Leaf) (gV p t l m κ z.2) *
              (umean (I → Leaf) (gU p t' m l κ w.1) * umean (I → Leaf) (gV p t' m l κ w.2)) *
              (umean (I → Leaf) (c l z) * umean (I → Leaf) (c m w)) :=
              mul_le_mul_of_nonneg_left (mean_neg C h (cap_mono T (Rq t z hz)) (cap_mono T (Rq t' w hw)))
                (mul_nonneg (mul_nonneg (umean_nonneg fun r => gU_nonneg _ _ _ _ k0 _ r) (umean_nonneg fun r => gV_nonneg _ _ _ _ k0 _ r))
                  (mul_nonneg (umean_nonneg fun r => gU_nonneg _ _ _ _ k0 _ r) (umean_nonneg fun r => gV_nonneg _ _ _ _ k0 _ r)))
          _ = _ := by simp only [Tm]; ring

/-- **Same leaf.** -/
theorem same {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} (h1 : K1OK q K1) (p : I → Owner) {t t' : Owner}
    (ht : t.2.2 ≠ t'.2.2) (l : Leaf) {f : Fam} (ok : f.Ok q) :
    umean (I → Leaf) (fun r => pr p t l r * pr p t' l r * (f.E (hc (clG p t) l r) (hc (clG p t') l r) *
      f.be ^ (hc (clL p t \ clG p t) l r + hc (clL p t' \ clG p t') l r) * f.e1 ^ hc (clC p t t') l r * f.e0 ^ (q - hc univ l r))) ≤
      mrg K1 f (sA p t) (sB p t) (sA p t') (sB p t') * f.v ^ (sH p t + sH p t') * f.u ^ (clC p t t').card := by
  set C := clC p t t' with hCd
  set H := (clL p t \ clG p t) ∪ (clL p t' \ clG p t') with hHd
  have e0 := ok.e00
  have be0 := ok.be0
  have e10 := ok.e10
  have dis := dL p ht
  have dH : Disjoint (clL p t \ clG p t) (clL p t' \ clG p t') := disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset dis)
  have dG : Disjoint (clG p t) (clG p t') := disjoint_of_subset_left (clG_sub p t) (disjoint_of_subset_right (clG_sub p t') dis)
  have dGH : Disjoint (clG p t ∪ clG p t') H := by
    have a1 := disjoint_left.mp dis
    rw [disjoint_left]; intro i
    have a1 := @a1 i; have a2 := @clG_sub _ _ _ p t i; have a3 := @clG_sub _ _ _ p t' i
    simp only [hHd, mem_union, mem_sdiff]; tauto
  have dC : Disjoint (clG p t ∪ clG p t' ∪ H) C := by
    rw [disjoint_left]; intro i
    have a2 := @clG_sub _ _ _ p t i; have a3 := @clG_sub _ _ _ p t' i
    simp only [hHd, hCd, clC, mem_union, mem_sdiff, mem_compl]; tauto
  have cH : H.card = sH p t + sH p t' := by rw [hHd, card_union_of_disjoint dH, card_H, card_H]
  have un : (univ : Finset I) = (clL p t ∪ clL p t') ∪ C := (union_compl _).symm
  have cU : q = (clG p t).card + (clG p t').card + H.card + C.card := by
    rw [← hI, ← card_univ, un, card_union_of_disjoint disjoint_compl_right, card_union_of_disjoint dis, card_L, card_L, card_G, card_G, cH]; ring
  let g : Owner → ℕ → (I → Leaf) → ℚ := fun t X r => if hc (clG p t) l r = X then pr p t l r else 0
  have gD : ∀ t X, Dep (clG p t) (g t X) := fun t X r r' h => by simp only [g]; rw [hc_dep _ l r r' h, pr_dep p t l r r' h]
  have g0 : ∀ t X r, 0 ≤ g t X r := fun t X r => by simp only [g]; have := pr_nonneg p t l r; split_ifs <;> simp [this]
  let wH : (I → Leaf) → ℚ := fun r => f.be ^ hc H l r * f.e0 ^ (H.card - hc H l r)
  let wC : (I → Leaf) → ℚ := fun r => f.e1 ^ hc C l r * f.e0 ^ (C.card - hc C l r)
  have hD : Dep H wH := fun r r' h => by simp only [wH]; rw [hc_dep _ l r r' h]
  have hCD : Dep C wC := fun r r' h => by simp only [wC]; rw [hc_dep _ l r r' h]
  let cf : ℕ → ℕ → ℚ := fun X Y => f.E X Y * f.e0 ^ ((clG p t).card - X + ((clG p t').card - Y))
  have key : ∀ r, pr p t l r * pr p t' l r * (f.E (hc (clG p t) l r) (hc (clG p t') l r) *
      f.be ^ (hc (clL p t \ clG p t) l r + hc (clL p t' \ clG p t') l r) * f.e1 ^ hc C l r * f.e0 ^ (q - hc univ l r)) =
      ∑ X ∈ range ((clG p t).card + 1), ∑ Y ∈ range ((clG p t').card + 1), cf X Y * (g t X r * g t' Y r * wH r * wC r) := fun r => by
    have b1 := hc_le (clG p t) l r
    have b2 := hc_le (clG p t') l r
    have b3 := hc_le H l r
    have b4 := hc_le C l r
    have hh : hc H l r = hc (clL p t \ clG p t) l r + hc (clL p t' \ clG p t') l r := hc_union dH l r
    have b5 : hc univ l r = hc (clG p t) l r + hc (clG p t') l r + hc H l r + hc C l r := by
      rw [un, hc_union disjoint_compl_right, hc_union dis, hc_L, hc_L, hh]; ring
    rw [sum_eq_single (hc (clG p t) l r), sum_eq_single (hc (clG p t') l r)]
    · simp only [cf, g, wH, wC, if_true]
      rw [← hh, show q - hc univ l r = ((clG p t).card - hc (clG p t) l r + ((clG p t').card - hc (clG p t') l r)) +
        (H.card - hc H l r) + (C.card - hc C l r) by omega, pow_add (f.e0) (_ + _) (C.card - _), pow_add f.e0 _ (H.card - _)]
      ring
    · intro Y _ hY; simp [g, hY.symm]
    · intro hn; exact absurd (mem_range.mpr (by omega)) hn
    · intro X _ hX; simp [g, hX.symm]
    · intro hn; exact absurd (mem_range.mpr (by omega)) hn
  rw [umean_congr key, umean_sum]
  unfold mrg
  rw [← card_G, ← card_G, sum_mul, sum_mul]
  refine sum_le_sum fun X hX => ?_
  rw [umean_sum, sum_mul, sum_mul]
  refine sum_le_sum fun Y hY => ?_
  have hX' := mem_range.mp hX
  have hY' := mem_range.mp hY
  rw [umean_mul_left, indep (((gD t X).mul (gD t' Y)).mul hD) hCD dC, indep ((gD t X).mul (gD t' Y)) hD dGH, indep (gD t X) (gD t' Y) dG]
  have mH : umean (I → Leaf) wH = f.v ^ (sH p t + sH p t') := by rw [← cH]; exact mean_pow H l f.be f.e0
  have mC : umean (I → Leaf) wC = f.u ^ C.card := mean_pow C l f.e1 f.e0
  rw [mH, mC]
  have k1 := pr_K1 hI h1 p t l (x := X) (by omega)
  have k2 := pr_K1 hI h1 p t' l (x := Y) (by omega)
  have kk := mul_le_mul k1 k2 (umean_nonneg (g0 t' Y)) ((umean_nonneg (g0 t X)).trans k1)
  have v0 : 0 ≤ f.v := by unfold Fam.v; linarith
  have u0 : 0 ≤ f.u := by unfold Fam.u; linarith
  have E0 := ok.E0 X Y (by omega)
  calc _ = umean (I → Leaf) (g t X) * umean (I → Leaf) (g t' Y) * (cf X Y * f.v ^ (sH p t + sH p t') * f.u ^ C.card) := by ring
    _ ≤ K1 (sA p t) (sB p t) X * K1 (sA p t') (sB p t') Y * (cf X Y * f.v ^ (sH p t + sH p t') * f.u ^ C.card) :=
      mul_le_mul_of_nonneg_right kk (by positivity)
    _ = _ := by simp only [cf]; ring
end PWS
end

/-! ### `S2795/PairD0.lean` -/
section
/-! The step D0: `d0_step` and `absorb`. -/
namespace PWS
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mom mom_split mom_succ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-- **Step D0.** Two targets with different last leaves, one middle round. -/
theorem d0_step {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (h1 : K1OK q K1) (hD : KDOK q KD)
    {κ κ' : ℚ} {W X NW NX : Tab} {fs : List Fam} (hf : ∀ f ∈ fs, f.Ok q) (tW : TabOk q κ W) (tX : TabOk q κ' X)
    (nW : NextOk KD q κ W NW) (nX : NextOk KD q κ' X NX) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ (d0B K1 [W, X] [])) (m : M1OK q Φ (m1B fs)) :
    D0OK q (pairRound Φ) (d0B K1 [NW, NX] fs) := by
  intro p t t' ht
  have hne : t ≠ t' := fun h => ht (by rw [h])
  have cC : q - (clL p t).card - (clL p t').card = (clC p t t').card := by
    unfold clC; rw [card_compl, hI, card_union_of_disjoint (dL p ht), Nat.sub_sub]
  have lq : ∀ t, sA p t + sB p t + sH p t ≤ q := fun t => by rw [← card_L, ← hI]; exact card_le_univ _
  rw [cC]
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
  -- same leaf
  have S : V l l ≤ (fs.map fun f => mrg K1 f (sA p t) (sB p t) (sA p t') (sB p t') * f.v ^ (sH p t + sH p t') *
      f.u ^ (clC p t t').card).sum := by
    have step : V l l ≤ umean (I → Leaf) fun r => (fs.map fun f => pr p t l r * pr p t' l r * (f.E (hc (clG p t) l r) (hc (clG p t') l r) *
        f.be ^ (hc (clL p t \ clG p t) l r + hc (clL p t' \ clG p t') l r) * f.e1 ^ hc (clC p t t') l r * f.e0 ^ (q - hc univ l r))).sum := by
      refine umean_mono fun r => ?_
      have := m (fun i => shift (p i) (r i)) (shift t l) (shift t' l) rfl (fun h => ht (congrArg Prod.fst h))
      obtain ⟨a1, a2, a3, a4⟩ := state p t l r
      obtain ⟨b1, b2, b3, b4⟩ := state p t' l r
      have g1 := card_G (fun i => shift (p i) (r i)) (shift t l)
      have g2 := card_G (fun i => shift (p i) (r i)) (shift t' l)
      have u : hc univ l r = hc (clL p t) l r + hc (clL p t') l r + hc (clC p t t') l r := by
        rw [← hc_union (dL p ht), ← hc_union (by unfold clC; exact disjoint_compl_right)]; unfold clC; rw [union_compl]
      have l1 := hc_L p t l r
      have l2 := hc_L p t' l r
      have hH : hc univ l r - (hc (clG p t) l r + hc (clL p t \ clG p t) l r) - (hc (clG p t') l r + hc (clL p t' \ clG p t') l r) =
        hc (clC p t t') l r := by omega
      rw [g1, g2, a1, a2, a4, b1, b2, hH] at this
      refine (mul_le_mul_of_nonneg_left this (pp l l r)).trans_eq ?_
      unfold m1B
      rw [← List.sum_map_mul_left]
    refine step.trans ?_
    clear step m
    induction fs with
    | nil => simp [umean_const]
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [umean_add]
      exact add_le_add (same hI h1 p ht l (hf f (by simp))) (ih fun f hm => hf f (by simp [hm]))
  -- different leaves
  have Dm : ∀ m ∈ univ.erase l, V l m ≤
      alK KD κ W q (dvl l m) (sA p t) (sB p t) (sH p t) * alK KD κ W q (dvl l m) (sA p t') (sB p t') (sH p t') +
      alK KD κ' X q (dvl l m) (sA p t) (sB p t) (sH p t) * alK KD κ' X q (dvl l m) (sA p t') (sB p t') (sH p t') := fun m hm => by
    have hlm : l ≠ m := (ne_of_mem_erase hm).symm
    refine le_trans ?_ (add_le_add (cross hI hD p ht hlm tW) (cross hI hD p ht hlm tX))
    rw [← umean_add]
    refine umean_mono fun r => ?_
    have := d (fun i => shift (p i) (r i)) (shift t l) (shift t' m) hlm
    obtain ⟨a1, a2, a3, _⟩ := state p t l r
    obtain ⟨b1, b2, b3, _⟩ := state p t' m r
    rw [a1, a2, a3, b1, b2, b3] at this
    simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left this (pp l m r)
  rw [← add_sum_erase _ _ (mem_univ l)]
  have D' := sum_le_sum Dm
  rw [leaves l fun d => alK KD κ W q d (sA p t) (sB p t) (sH p t) * alK KD κ W q d (sA p t') (sB p t') (sH p t') +
      alK KD κ' X q d (sA p t) (sB p t) (sH p t) * alK KD κ' X q d (sA p t') (sB p t') (sH p t')] at D'
  obtain ⟨w0, w⟩ := nW _ _ _ (lq t)
  obtain ⟨w0', w'⟩ := nW _ _ _ (lq t')
  obtain ⟨x0, x⟩ := nX _ _ _ (lq t)
  obtain ⟨x0', x'⟩ := nX _ _ _ (lq t')
  have c1 := cs3 w0 w0' w w'
  have c2 := cs3 x0 x0' x x'
  simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith

end PWS
end

/-! ### `S2795/PairD0Sound.lean` -/
section
/-!
# Soundness of the kernel program for step D0
-/
namespace PWS
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mom mom_split mom_succ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PD0
open PDW
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open Finset

/-- The law with two leaves gives the law with one. -/
theorem k1_of_kd {q : ℕ} {KT : List (List (List ℕ))} (h : KDOK q (kdQ KT)) : K1OK q (k1Q KT) := by
  exact k1_sum h

/-- **Soundness of one round.** If the program does not fail, it hands tables `W'`, `X'`, `G'` to its continuation, and they bound the pair
value one round earlier: `W W + X X + merge terms`, and also `W W + G G`. -/
theorem sliceR_sound {Q q : ℕ} (hQ : q ≤ Q) (h28 : Q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) (law : KDOK q (kdQ KT))
    {kW tW kX tX kW' kG' eW eG eW' eG' g1 g2 : ℕ} (sW : eW' + tW = eW + 57) (sG : eG' + tX = eG + 57) {f1 f2 : FamL}
    (s1 : eG' + f1.t = g1 + 104) (s2 : eG' + f2.t = g2 + 104) (p1 : 0 < f1.e0) (p2 : 0 < f2.e0)
    {W G : List (List (List ℕ))} {k : List (List (List ℕ)) → List (List (List ℕ)) → List (List (List ℕ)) → ℕ}
    (hr : sliceR q KT kW tW kX tX kW' kG' f1 f2 W G k ≠ 0) :
    ∃ W' X' G', sliceR q KT kW tW kX tX kW' kG' f1 f2 W G k = k W' X' G' ∧
      TabOk q ((kW' : ℚ) / 2 ^ 16) (tabQ W' eW') ∧ TabOk q ((kG' : ℚ) / 2 ^ 16) (tabQ G' eG') ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ Φ : (I → Owner) → Owner → Owner → ℚ,
        D0OK q Φ (d0B (k1Q KT) [tabQ W eW, tabQ G eG] []) → M1OK q Φ (m1B [famQ f1 g1, famQ f2 g2]) →
        D0OK q (pairRound Φ) (d0B (k1Q KT) [tabQ W' eW', tabQ X' eG'] [famQ f1 g1, famQ f2 g2]) ∧
        D0OK q (pairRound Φ) (d0B (k1Q KT) [tabQ W' eW', tabQ G' eG'] []) := by
  have hq : q ≤ 28 := hQ.trans h28
  unfold sliceR at hr ⊢
  obtain ⟨c1, hr⟩ := cond_ne hr
  rw [cond_tr _ _ c1]
  obtain ⟨c2, hr⟩ := cond_ne hr
  rw [cond_tr _ _ c2]
  simp only [fn2_eq, fn3_eq] at hr ⊢
  obtain ⟨hl, hr⟩ := cond_ne hr
  rw [cond_tr _ _ hl]
  obtain ⟨Wc, XW, e1, r1, o1⟩ := clo_tab (shp_rep c1) hr
  rw [e1] at hr ⊢
  obtain ⟨Gc, XG, e2, r2, o2⟩ := clo_tab (shp_rep c2) hr
  rw [e2] at hr ⊢
  unfold d0R at hr ⊢
  obtain ⟨Wn, YW, e3, r3, n3⟩ := nextD_ok hQ hq hK r1 hr
  rw [e3] at hr ⊢
  obtain ⟨W', XW', e4, r4, o4⟩ := clo_tab r3 hr
  rw [e4] at hr ⊢
  obtain ⟨X', YX, e5, r5, n5⟩ := nextD_ok hQ hq hK r2 hr
  rw [e5] at hr ⊢
  obtain ⟨Gn, YG, S1, S2, e6, r6, F1, F2, sq6⟩ := xg3_ok hQ hq hK hl r5 hr
  rw [e6] at hr ⊢
  obtain ⟨G', XG', e7, r7, o7⟩ := clo_tab r6 hr
  refine ⟨W', X', G', e7, (o4 eW').1, (o7 eG').1, fun {I} _ _ hI Φ d m => ?_⟩
  rw [k1Q_eq, tabQ_eq, tabQ_eq] at d
  rw [famQ_eq, famQ_eq] at m ⊢
  rw [k1Q_eq, tabQ_eq, tabQ_eq, tabQ_eq]
  have D := d0_step hI (k1_of_kd law) law (fs := [famN f1 g1, famN f2 g2]) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      exacts [famN_ok q g1 p1, famN_ok q g2 p2])
    (o1 eW).1 (o2 eG).1 (next_up (n3 eW eW' sW) (o4 eW').2) (n5 eG eG' sG)
    (d0_up hI (tabN_nn W eW) (tabN_nn G eG) (o1 eW).2 (o2 eG).2 d) m
  refine ⟨D, fun p t t' ht => (D p t t' ht).trans ?_⟩
  have hC : sA p t + sB p t + sH p t + (sA p t' + sB p t' + sH p t') + (q - (clL p t).card - (clL p t').card) = q := by
    rw [← card_L, ← card_L]
    have : (clL p t).card + (clL p t').card ≤ q := by rw [← card_union_of_disjoint (dL p ht), ← hI]; exact card_le_univ _
    omega
  generalize q - (clL p t).card - (clL p t').card = C at *
  generalize sA p t = a at *
  generalize sB p t = b at *
  generalize sH p t = h at *
  generalize sA p t' = a' at *
  generalize sB p t' = b' at *
  generalize sH p t' = h' at *
  let T : (ℕ → ℕ → ℕ → ℕ) → Tab := fun S a b h => (S (min a 8) (a + b - min a 8) h : ℕ) / 2 ^ eG'
  have m1 : _ ≤ T S1 a b h * T S1 a' b' h' := fam_mrg F1 p1 s1 hC
  have m2 : _ ≤ T S2 a b h * T S2 a' b' h' := fam_mrg F2 p2 s2 hC
  have key : ∀ a b h, a + b + h ≤ q → tabN X' eG' a b h ^ 2 + ([S1, S2].map fun S => T S a b h ^ 2).sum ≤ tabN G' eG' a b h ^ 2 := fun a b h hq => by
    refine le_trans ?_ (pow_le_pow_left₀ (tabN_nn Gn eG' a b h) ((o7 eG').2 a b h hq) 2)
    have s := sq6 (min a 8) (a + b - min a 8) h
    unfold tabN
    rw [at3_rep r5 (min_le_right a 8) (by omega), at3_rep r6 (min_le_right a 8) (by omega)]
    simp only [T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, div_pow]
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← add_assoc]; exact_mod_cast s
  have c := cs_list [S1, S2] (fun S => T S a b h) (fun S => T S a' b' h') (tabN_nn G' eG' a b h) (tabN_nn G' eG' a' b' h')
    (key a b h (by omega)) (key a' b' h' (by omega))
  rw [k1Q_eq]
  simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c ⊢
  clear key
  clear_value T
  linarith
end PWS
end

/-! ### `S2795/PairLastNum.lean` -/
section
/-!
# Kernel program for the moments of the last round (`LNum.lean`)

`NP` packs the word counts `tN a b c` in bytes (checked by `npC`). `numC` forms the signed coefficients once and then sums powers for each load.
-/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option linter.unusedSectionVars false
namespace PWL
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_sib mean_sq meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT sum_if t1 t2 t3 tN tNQ tN_U u0 u0_le u1 u1_le u2 u2_le u_sib w14 NP SigL cnt eA eH eS ex3 lu lv mean3 mean_all mean_ind mean_prod mean_two npC numC num_ck
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mean_prod mean_two mom mom_split mom_succ nQ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PWS
open PD0
open PDW
open P512
open PW
open ShrincsGolfCandidate.M167_2832.SplitFast (nth forceL forceL_eq)
open ShrincsGolfCandidate.CodeW (digitsOf words words_length)
open Finset

/-! ### Word counts -/
def wt14T : List (List ℕ) := [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1], [4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 0], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0], [0, 1, 1, 1, 2, 2, 2, 2, 2, 0, 0, 0, 0]]
noncomputable def wt14xy (x y : ℕ) : ℕ := nth 0 (nth [] wt14T x) y
def ps14 : List (List ℕ) := [[0, 4, 7, 10, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30], [0, 4, 7, 10, 13, 16, 18, 20, 22, 24, 26, 28, 30, 32], [0, 3, 6, 9, 12, 15, 17, 19, 21, 23, 25, 27, 29, 31], [0, 3, 6, 9, 12, 15, 17, 19, 21, 23, 25, 27, 29, 31], [0, 3, 6, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 30], [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 26], [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 25], [0, 1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 20, 20], [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 17, 17, 17], [0, 0, 1, 2, 3, 5, 7, 9, 11, 13, 13, 13, 13, 13]]
noncomputable def nRowW (b c x : ℕ) : ℕ :=
  cond (Nat.beq c 0) 0 (Nat.sub (nth 0 (nth [] ps14 x) b) (nth 0 (nth [] ps14 x) (Nat.min b (Nat.sub (Nat.sub 18 x) c))))

theorem w14 : words 14 = (List.range 10).flatMap fun x => (List.range 13).flatMap fun y => List.replicate (wt14xy x y) [x, y, 17 - x - y] := by decide +kernel
theorem wt14xy_zero : ∀ x < 10, ∀ y < 13, 17 < x + y → wt14xy x y = 0 := by decide +kernel
theorem ps14_ok : ∀ x < 10, ∀ k ≤ 13, nth 0 (nth [] ps14 x) k = ∑ y ∈ range k, wt14xy x y := by decide +kernel

theorem nQ_sum (a b c : ℕ) : nQ a b c = ∑ x ∈ range 10, ∑ y ∈ range 13, if x < a ∧ y < b ∧ 17 - x - y < c then wt14xy x y else 0 := by
  have L := words_length 14 (by decide)
  have e := sum_getD (fun w : List ℕ => if w.getD 0 0 < a ∧ w.getD 1 0 < b ∧ w.getD 2 0 < c then 1 else 0) [] (words 14)
  rw [L, w14, sum_fm, sum_lr, ← w14] at e
  unfold nQ dg digitsOf
  rw [← Finset.sum_range fun k => if ((words 14).getD k []).getD 0 0 < a ∧ ((words 14).getD k []).getD 1 0 < b ∧ ((words 14).getD k []).getD 2 0 < c then 1 else 0]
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

/-! ### Program -/
theorem c0' (j : ℕ) : cond (Nat.beq j 0) 12 13 = if j = 0 then 12 else 13 := by cases j <;> rfl
noncomputable def eA (N i j k : ℕ) : List ℕ :=
  fn (Nat.succ i) fun i' => fn (Nat.succ j) fun j' => fn (Nat.succ k) fun k' =>
  fn (nt N i j k) fun a => fn (nt N i j' k') fun b => fn (nt N i' j k') fun c => fn (nt N i' j' k) fun d =>
  fn (nt N i j k') fun e => fn (nt N i j' k) fun f => fn (nt N i' j k) fun g => fn (nt N i' j' k') fun h =>
  [a + b + c + d, e + f + g + h, a * a + b * b + c * c + d * d, e * e + f * f + g * g + h * h,
    Nat.add (Nat.add a (cond (Nat.ble 13 j) (nt N i (cond (Nat.beq k 0) 12 13) 20) 0)) (cond (Nat.ble 10 i) 510 0)]
noncomputable def eS (N i j k : ℕ) : List ℕ :=
  fn (Nat.succ i) fun i' => fn (Nat.succ j) fun j' => fn (Nat.succ k) fun k' =>
  fn (nt N i 13 j) fun a => fn (nt N i 13 j') fun b => fn (nt N i 13 k) fun c => fn (nt N i 13 k') fun d =>
  fn (nt N i' 13 j) fun e => fn (nt N i' 13 j') fun f => fn (nt N i' 13 k) fun g => fn (nt N i' 13 k') fun h =>
  [a * c + b * d + e * h + f * g, a * d + b * c + e * g + f * h,
    Nat.add (Nat.add (nt N i (cond (Nat.beq k 0) 12 13) j) (nt N i (cond (Nat.beq j 0) 12 13) k)) (cond (Nat.ble 10 i) 510 0)]
noncomputable def eH (N j k : ℕ) : List ℕ :=
  [nt N 10 j k + nt N 10 (Nat.succ j) (Nat.succ k), nt N 10 j (Nat.succ k) + nt N 10 (Nat.succ j) k,
    Nat.add (nt N 10 j k) (cond (Nat.ble 13 j) (nt N 10 (cond (Nat.beq k 0) 12 13) 20) 0)]
noncomputable def numC (N : ℕ) (u v : List ℕ) : Bool :=
  fn4 (tb3 (eA N) 11 14 21) fun A => fn4 (tb3 (eS N) 11 21 21) fun S => fn3 (tb2 (eH N) 14 21) fun H => fn1 (halfs H) fun P => fn1 facs fun F =>
  allL (fun a => fn (Nat.pow 2 96) fun s => fn (Nat.pow 1020 a) fun d =>
    cond (Nat.ble (sw2 1 2 a H) (sw2 0 2 a H)) (cond (Nat.ble (Nat.mul s (sw3 0 4 a A)) (Nat.add (Nat.mul s (sw3 1 4 a A)) (Nat.mul (nth 0 u a) (Nat.mul 255 d))))
      (Nat.ble (Nat.mul s (Nat.add (Nat.add (sw3 2 4 a A) (sw3 0 2 a S)) (Nat.mul 2 (conv P F a))))
        (Nat.add (Nat.mul s (Nat.add (sw3 3 4 a A) (sw3 1 2 a S))) (Nat.mul (nth 0 v a) (Nat.mul (Nat.mul 255 1020) d)))) false) false) (List.range 29)

def lu : List ℕ := [0,178499435729945797115789139,6890087178191955246374596046,16696598920063399043460467434,25232670601605716167846139579,32294766968979888361254524489,38086713457732797314633661023,42839220783506054004288832806,46756627994714034031952284700,50008424788207531427471130994,52730693740960438455904223242,55030685066084765975634152180,56992112920283995293927111619,58680101698310422296978170980,60145372282690602940850389367,61427597455612929529958429975,62558007474757099171880703646,63561376995418133342026304738,64457526061578163642455195453,65262450072671703176996977351,65989170962272286437839947991,66648380591478594291381648303,67248929712542718397808701353,67798202059424249628632577755,68302402697331819473939560330,68766782042899402001000644577,69195811311501125693878383567,69593321027215895843632231732,69962611231435561099443604807]
def lv : List ℕ := [0,428240967069434305467513,917864877350822751178103393,4537790957962206768648138391,9561187904702254548576645414,14962657241244585027991484506,20189131586711689129984797520,24997019526395389762494251516,29310573330418663743923266231,33135839781799181469657421105,36513891803648923187657435568,39497102641666120415976587605,42137952182584446165070132383,44484318535715728939850026841,46577967259229512548277529958,48454518237044594544942395714,50144021668653487400685275312,51671722917942876060896084568,53058825572807828611130496813,54323176111390986220321498258,55479847891799937762710133905,56541626352552039099789131227,57519406704326765879636667352,58422517854685161013910138592,59258985751585271927845635228,60035747654202275691767395991,60758826915605903087065863482,61433476061926914237012211152,62064294406403140890638139283]
noncomputable def terminalChunk (N : ℕ) (u v loads : List ℕ) : Bool :=
  fn4 (tb3 (eA N) 11 14 21) fun A => fn4 (tb3 (eS N) 11 21 21) fun S => fn3 (tb2 (eH N) 14 21) fun H => fn1 (halfs H) fun P => fn1 facs fun F =>
  allL (fun a => fn (Nat.pow 2 96) fun s => fn (Nat.pow 1020 a) fun d =>
    cond (Nat.ble (P512L.sw2 1 2 a H) (P512L.sw2 0 2 a H)) (cond (Nat.ble (Nat.mul s (sw3 0 4 a A)) (Nat.add (Nat.mul s (sw3 1 4 a A)) (Nat.mul (nth 0 u a) (Nat.mul 255 d))))
      (Nat.ble (Nat.mul s (Nat.add (Nat.add (sw3 2 4 a A) (sw3 0 2 a S)) (Nat.mul 2 (conv P F a))))
        (Nat.add (Nat.mul s (Nat.add (sw3 3 4 a A) (sw3 1 2 a S))) (Nat.mul (nth 0 v a) (Nat.mul (Nat.mul 255 1020) d)))) false) false) loads
private theorem allL_of {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = true) : allL p l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change cond (p a) (allL p l) false = true
    rw [h a (by simp),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl
theorem num_ck : numC NP lu lv = true := by
  have chk : ∀ i < 4, terminalChunk NP lu lv
      ((List.range (min 8 (29-8*i))).map (fun j => 8*i+j)) = true := by
    intro i hi
    interval_cases i <;> decide +kernel
  unfold numC
  unfold terminalChunk at chk
  simp only [fn_eq,fn1_eq,fn3_eq,fn4_eq] at chk ⊢
  apply allL_of
  intro a ha
  have ha := List.mem_range.mp ha
  exact allL_ok (chk (a/8) (by omega)) a (List.mem_map.mpr ⟨a%8,List.mem_range.mpr (by omega),by omega⟩)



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
  unfold eS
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
theorem sH_ok (T : TbOk N) (a : ℕ) : SH a = (sw2 0 2 a (tb2 (eH N) 14 21) : ℚ) - sw2 1 2 a (tb2 (eH N) 14 21) := by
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
theorem num28 {a : ℕ} (ha : a ≤ 28) : r1 a ≤ ((nth 0 lu a : ℕ) : ℚ) / 2 ^ 96 ∧ r2 a ≤ ((nth 0 lv a : ℕ) : ℚ) / 2 ^ 96 := num_ok np num_ck ha
end PWL
end

/-! ### `S2795/PairLastReal.lean` -/
section
/-!
# `cL` is the last round of `coveredD` (`LReal.lean`)

Owner number `o < 512` of round 14 is the triple of its last three leaves (`ownT`).
-/
namespace PWL
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_sib mean_sq meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT sum_if t1 t2 t3 tN tNQ tN_U u0 u0_le u1 u1_le u2 u2_le u_sib w14 NP SigL cnt eA eH eS ex3 lu lv mean3 mean_all mean_ind mean_prod mean_two npC numC num_ck
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mean_prod mean_two mom mom_split mom_succ nQ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PWS
open ShrincsGolfCandidate.CodeW (Choice owner coveredLast meets leafSent child roundL roundN)

/-- The next owner of a middle round is `shift`. -/
theorem ownT_child {r : ℕ} (h2 : 2 ≤ r) (h14 : r < 14) (o : ℕ) (x : Leaf) : ownT (child r o x.val) = shift (ownT o) x := by
  have e : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos h14]
  have := x.isLt
  unfold ownT child shift; rw [e]; simp only [Prod.mk.injEq, Fin.ext_iff]; omega
theorem owner_lt (U : ℕ) (c : Choice) : owner U c 14 < 512 := by
  rw [owner, dif_pos (by omega)]; exact Nat.mod_lt _ (by decide)

/-- Last leaf and word of a choice. -/
def lst (c : Choice) : SigL := (Fin.cast (by decide) (c.lf 14), Fin.cast (by decide) (c.wd 14))
theorem lst_leaf (c : Choice) : c.leaf 14 = (lst c).1.val := rfl
theorem lst_dig (c : Choice) (d : ℕ) : c.digit 14 d = dg (lst c).2 d := rfl

variable {I : Type}
/-- **Coverage in the last round**, for the signatures `H`. -/
theorem covLast_iff (U : ℕ) (H : I → Choice) (t : Choice) :
    coveredLast U (Set.range H) t ↔ ∀ d < 3, ∃ i, ownT (owner U (H i) 14) = ownT (owner U t 14) ∧ meetL d (lst t) (lst (H i)) := by
  unfold coveredLast
  simp only [Set.exists_range_iff, ownT_inj (owner_lt _ _) (owner_lt _ _)]
  refine forall_congr' fun d => forall_congr' fun _ => exists_congr fun i => and_congr_right fun _ => ?_
  unfold meets leafSent meetL
  rw [show roundL 14 = 2 from rfl]
  simp only [lst_leaf, lst_dig]

section
attribute [local instance 10] Classical.propDecidable
/-- **`cL` is the real last-round share**: `t x` is any target with last leaf and word `x` on a path that ends in owner `o`. -/
theorem cL_real [Fintype I] (U : ℕ) (H : I → Choice) {o : ℕ} (t : SigL → Choice) (ho : ∀ x, owner U (t x) 14 = o) (hx : ∀ x, lst (t x) = x) :
    cL (fun i => ownT (owner U (H i) 14)) (ownT o) (fun i => lst (H i)) = ShrincsGolfCandidate.CodeW.umean SigL fun x => if coveredLast U (Set.range H) (t x) then 1 else 0 := by
  unfold cL
  simp only [covLast_iff, ho, hx]
  unfold ShrincsGolfCandidate.M167_2832.OccFirewall.umean ShrincsGolfCandidate.CodeW.umean
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  beta_reduce
  congr
end
end PWL
end
