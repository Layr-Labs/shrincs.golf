import ShrincsGolfCandidate.S2795.PairKSRoot
import ShrincsGolfCandidate.S2795.PairTJSound
import ShrincsGolfCandidate.S2795.PairK2Law
import ShrincsGolfCandidate.Match.CodeWTB
import ShrincsGolfCandidate.Match.CodeWTC
import ShrincsGolfCandidate.Match.CodeWTD
/-! # Weighted middle code: local laws, part 1 (`CodeWTE.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PairKDLaw.lean` -/
section
/-!
# Two-leaf counting lemma (`DLaw.lean`)

As `Law2.count`, with any weight `w` per leaf in place of `Y` per hit at `l`. With weight `Y` at `l`, `V` at a second leaf `m` that parts from
`l` at level `d`, and 1 elsewhere, the two one-signature sums are explicit: `own2` and `foreign2`.
-/

namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le W4 W4_open W4p WL WL_eq Wd base_ok cC card_wd cks_spec cksq_spec count count2 countQ countW covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gps_sum gpt_wd gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nu_gpt okS one oq_eq own2 ownRound ownRound_self own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sliceR_sound step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tw two_moments wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zpD_eq zp_eq

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Finset

section
attribute [local instance 10] Classical.propDecidable

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **Counting lemma, any weight per leaf**: the sum over all outcomes of any function `g` of the thresholds and of `∏ w (leaf)`. -/
theorem countW (M : Finset Z) (l : Leaf) (w : Leaf → ℤ) (g : ℕ → ℕ → ℕ → ℤ) (h0 : ∀ b c, g 10 b c = 0) (h1 : ∀ a c, g a 10 c = 0)
    (h2 : ∀ a b, g a b 8 = 0) : ∑ r : Z → Leaf, ∑ v : M → Wd, g (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) * ∏ i, w (r i) =
    ∑ a ∈ range 10, ∑ b ∈ range 10, ∑ c ∈ range 8, nu g a b c *
      ((∑ p : Leaf × Wd, ind (okS ![a, b, c] l p.1 p.2) * w p.1) ^ M.card * FW l (fl a b c) w (Fintype.card Z - M.card)) := by
  have c0 : ∀ r v, tau M l r v 0 ≤ 9 := fun r v => tau_cap M l r v 0
  have c1 : ∀ r v, tau M l r v 1 ≤ 9 := fun r v => tau_cap M l r v 1
  have c2 : ∀ r v, tau M l r v 2 ≤ 7 := fun r v => tau_cap M l r v 2
  simp_rw [fun r v => mob g h0 h1 h2 ((c0 r v).trans (by norm_num : 9 ≤ 10)) ((c1 r v).trans (by norm_num : 9 ≤ 10))
    ((c2 r v).trans (by norm_num : 7 ≤ 8)), sum_mul]
  have sw : ∀ (n : ℕ) (F : (Z → Leaf) → (M → Wd) → ℕ → ℤ), ∑ r, ∑ v, ∑ a ∈ range n, F r v a =
      ∑ a ∈ range n, ∑ r, ∑ v, F r v a := fun n F => by
    rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
  rw [sw]
  refine sum_congr rfl fun a ha => ?_
  rw [sw]
  refine sum_congr rfl fun b hb => ?_
  rw [sw]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at ha hb hc
  simp_rw [mul_assoc (nu g a b c), ← mul_sum]
  congr 1
  let t : Fin 3 → ℕ := ![a, b, c]
  have ht : ∀ j, t j ≤ cp j + 1 := fun j => by fin_cases j <;> simp [t, cp] <;> omega
  let O : (M → Leaf × Wd) → ℤ := fun p => ∏ i, (ind (okS t l (p i).1 (p i).2) * w (p i).1)
  let Fo : ({i // i ∉ M} → Leaf) → ℤ := fun r => ind (∀ d ∈ fl a b c, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) * ∏ i, w (r i)
  have e : ∀ (r : Z → Leaf) (v : M → Wd), ind (tau M l r v 0 ≤ a) * ind (tau M l r v 1 ≤ b) * ind (tau M l r v 2 ≤ c) *
      ∏ i, w (r i) = O (fun i => (r i, v i)) * Fo fun i => r i := fun r v => by
    have h := tau_le M l r v t ht
    rw [← ind_and, ← ind_and, ind_iff (show _ ↔ ∀ j, tau M l r v j ≤ t j by
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp [t, and_assoc]), ind_iff h, ind_and, ind_all,
      prod_split M]
    simp only [O, Fo, prod_mul_distrib]
    simp only [fl, t]
    ring
  simp_rw [e, ← sum_mul]
  have e2 := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) fun _ : Z => Leaf)
    (fun r => (∑ v : M → Wd, O fun i => (r i, v i)) * Fo fun i => r i)
    (fun q => (∑ v : M → Wd, O fun i => (q.1 i, v i)) * Fo q.2) fun r => rfl
  rw [e2, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← sum_mul, foreignW, Fintype.card_subtype_compl, Fintype.card_coe]
  congr 1
  have e3 := Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow M (fun _ => Leaf) fun _ => Wd) O
    (fun q => O fun i => (q.1 i, q.2 i)) fun p => rfl
  rw [Fintype.sum_prod_type] at e3
  rw [← e3]
  have e4 := sum_fn (F := M) fun p : Leaf × Wd => ind (okS t l p.1 p.2) * w p.1
  rw [Fintype.card_coe] at e4
  exact e4

/-! ### Two marked leaves -/

/-- Words of one own signature at a leaf that parts at level `d`. -/
def wd (d a b c : ℕ) : ℕ := if d = 0 then (if 8 < a then Tc 9 9 7 else 0) else if d = 1 then (if 8 < b then Tc a 9 7 else 0) else
  if 6 < c then Tc a b 7 else 0

theorem own2 (a b c : ℕ) {l m : Leaf} (h : l ≠ m) (Y V : ℤ) : ∑ p : Leaf × Wd, ind (okS ![a, b, c] l p.1 p.2) * w2 l m Y V p.1 =
    Tc a b c * Y + pbn a b c + wd (dvl l m) a b c * (V - 1) := by
  have e : ∀ p : Leaf × Wd, ind (okS ![a, b, c] l p.1 p.2) * w2 l m Y V p.1 =
      ind (okS ![a, b, c] l p.1 p.2) * (if p.1 = l then Y else 1) + if p.1 = m then ind (okS ![a, b, c] l m p.2) * (V - 1) else 0 := fun p => by
    unfold w2
    by_cases hm : p.1 = m
    · rw [hm, if_neg h.symm, if_pos rfl, if_pos rfl]; ring
    · rw [if_neg hm, if_neg hm]; ring
  simp_rw [e]
  rw [sum_add_distrib, own_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
  rw [← sum_mul, own_leaf]
  obtain ⟨h4, h3, h2, h1⟩ := dvl_agree l m h
  simp only [h3, h2, h1, if_false, wd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 2
  generalize dvl l m = d at h4
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp <;> congr

/-- **Counting lemma for two leaves.** -/
theorem count2 (M : Finset Z) {l m : Leaf} (h : l ≠ m) (Y V : ℤ) (g : ℕ → ℕ → ℕ → ℤ) (h0 : ∀ b c, g 10 b c = 0) (h1 : ∀ a c, g a 10 c = 0)
    (h2 : ∀ a b, g a b 8 = 0) : ∑ r : Z → Leaf, ∑ v : M → Wd, g (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) *
      (Y ^ (univ.filter fun i => r i = l).card * V ^ (univ.filter fun i => r i = m).card) =
    ∑ a ∈ range 10, ∑ b ∈ range 10, ∑ c ∈ range 8, nu g a b c *
      ((Tc a b c * Y + pbn a b c + wd (dvl l m) a b c * (V - 1)) ^ M.card * F2 (dvl l m) (fl a b c) (Fintype.card Z - M.card) Y V) := by
  have := countW M l (w2 l m Y V) g h0 h1 h2
  simp only [w2_prod, own2 _ _ _ h, foreign2 h] at this
  exact this
end
end PWS
end

/-! ### `S2795/PairKDProg.lean` -/
section
/-!
# The two-leaf local law as a kernel program (`DProg.lean`)

All outcomes with `a` own and `b` other signatures are packed in one number: slot `32 x + y` (`W` bits) holds the number of covered words, summed
over the outcomes with `x` hits at the target leaf and `y` at the second leaf.
-/
namespace PWD
open P512D hiding RCS cks cksq gps gpt kdC ksC tcp tjC
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open PD0 (fn fn1 fn2 fn3)
open P512L (g3 fc dP dN fil zp al)
open PWL (TT pb)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo tab)

/-- One grid point: open levels, positive and negative difference of the covered words, words of an own signature at the target leaf, at all other
leaves, and at one leaf that parts at level 0, 1, 2. -/
noncomputable def gpt (a b c : ℕ) : List ℕ :=
  [fc a b c, Nat.sub (dP TT a b c) (dN TT a b c), Nat.sub (dN TT a b c) (dP TT a b c), g3 TT a b c, pb a b c,
    cond (Nat.ble a 8) 0 (g3 TT 9 9 7), cond (Nat.ble b 8) 0 (g3 TT a 9 7), cond (Nat.ble c 6) 0 (g3 TT a b 7)]
/-- The grid points with a nonzero difference (235 of 800). -/
noncomputable def gps : List (List ℕ) := fo (fun i r => fn1 (gpt (Nat.div i 80) (Nat.mod (Nat.div i 8) 10) (Nat.mod i 8)) fun e =>
  cond (Nat.beq (Nat.add (get 0 e 1) (get 0 e 2)) 0) r (e :: r)) [] (List.range 800)
noncomputable def cks (V Y d : ℕ) (AP AN F : List (List ℕ)) (s : ℕ) (R : List (List ℕ)) : Bool :=
  fn (Nat.pow 8 s) fun E =>
  cond (al 8 fun a => cond (Nat.ble a s) (fn (Nat.sub s a) fun b => fn (Nat.sub (zp AP F a b) (zp AN F a b)) fun z =>
      fn (Nat.mul (Nat.pow 255 (Nat.succ a)) E) fun D => fn (Nat.add (Nat.mul 3 (Nat.sub (cond (Nat.ble s 8) s 8) a)) d) fun i => ckz V Y s a i D z R) true)
    (cond (Nat.ble 8 s) (fn (Nat.pow (Nat.add (Nat.add Y V) 6) s) fun z => ckz V Y s 8 d E z R) true) false
/-- **The check** for a second leaf that parts at level `d`: the literal `K` bounds the local law for all loads up to `q`. -/
noncomputable def kdC (W q d : ℕ) (K : List (List (List ℕ))) : Bool :=
  fn (Nat.pow 2 W) fun V => fn (Nat.pow V 32) fun Y => fn2 gps fun G => fn3 (tab 8 fun S => fil S G) fun LL => fn2 (ow LL V Y d 1) fun AP =>
  fn2 (ow LL V Y d 2) fun AN => fn2 (pwr V Y q) fun PW => fn2 (fr PW q d) fun F =>
  al (Nat.succ q) fun s => fn2 (get [] K s) fun R => cks V Y d AP AN F s R
end PWD
end

/-! ### `S2795/PairKDSound.lean` -/
section
/-!
# The kernel check proves the two-leaf law (`DSound.lean`)
-/
namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le W4 W4_open W4p WL WL_eq Wd base_ok cC card_wd cks_spec cksq_spec count count2 countQ countW covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gps_sum gpt_wd gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nu_gpt okS one oq_eq own2 ownRound ownRound_self own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sliceR_sound step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tw two_moments wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open Finset
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_prod mean_sib mean_sq mean_two meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT start_ok sum_if t1 t2 t3 tN tNQ tN_U tabC u0 u0_le u1 u1_le u2 u2_le u_sib w14
open PWL
open P512D hiding RCS cks cksq gps gpt kdC ksC sqC tcp tjC
open PWD
open PD0 hiding cnt
open PDW
open ShrincsGolfCandidate.M167_2832.SplitPack (pack)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab ac get_tab get_eq ac_eq fo_eq sumR)

/-! ### Other signatures -/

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

theorem cks_spec {W d s : ℕ} {AP AN F R : List (List ℕ)} (h : cks (2 ^ W) ((2 ^ W) ^ 32) d AP AN F s R = true) {x y : ℕ} (hxy : x + y ≤ s) :
    (∀ a < 8, a ≤ s → a + x ≠ 0 → slot W (Nat.sub (zp AP F a (s - a)) (zp AN F a (s - a))) (32 * x + y) * 2 ^ 40 ≤
      255 ^ (a + 1) * 8 ^ s * (get 0 (get [] R x) y / (2 ^ 128) ^ (3 * (min s 8 - a) + d) % 2 ^ 128)) ∧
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
      255 ^ (a + 1) * 8 ^ s * (at3' K s x y / (2 ^ 128) ^ (3 * (min s 8 - a) + d) % 2 ^ 128)) ∧
    (8 ≤ s → slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ s) (32 * x + y) * 2 ^ 40 ≤ 8 ^ s * (at3' K s x y / (2 ^ 128) ^ d % 2 ^ 128)) := by
  unfold kdC at h
  rw [fn_eq, fn_eq, fn2_eq, fn3_eq, fn2_eq, fn2_eq, fn2_eq, fn2_eq] at h
  have h1 := al_iff h s (Nat.lt_succ_of_le hs)
  rw [fn2_eq] at h1
  exact cks_spec h1 hxy

theorem frZ_le_tw (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : frZ M l r v ≤ (tw M l r v : ℚ) / 255 := by
  by_cases h : M.Nonempty ∨ ∃ i, r i = l
  · exact (frZ_tw M l r v h).le
  · rw [frZ_zero M l r v h]; positivity

/-- **The two-leaf law holds for the literal `K`** if the three closed checks pass. -/
theorem kd_ok {W q : ℕ} {K : List (List (List ℕ))} (hq : q < 32) (hW : 8 ^ q * 255 ^ 8 < 2 ^ W) (hc : ∀ d < 3, kdC W q d K = true) :
    KDOK q (kdQ K) := by
  intro Z _ _ M l m x y hlm hZ hxy
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card Z = s := ⟨_, rfl⟩
  rw [hs] at hZ hxy ⊢
  have hMs : M.card ≤ s := hs ▸ card_le_univ M
  obtain ⟨c1, c2⟩ := kdC_spec (hc _ (dvl_agree l m hlm).1) hZ hxy
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hs]
  have cW : Fintype.card (M → Wd) = 255 ^ M.card := by rw [Fintype.card_fun, card_wd, Fintype.card_coe]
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
    · refine lt_of_le_of_lt ((sum_le_sum fun p _ => (Tc_le _ _ _ : tw M l p.1 p.2 ≤ 255)).trans ?_) hW
      rw [sum_const, card_univ, Fintype.card_prod, cL, cW, smul_eq_mul, mul_assoc, ← pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hZ) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    push_cast at spec'
    have main : (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x ∧
        (univ.filter fun i => r i = m).card = y then frZ M l r v else 0) * (255 ^ (M.card + 1) * 8 ^ s) ≤
        ∑ r : Z → Leaf, ∑ v : M → Wd, if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then
          (tw M l r v : ℚ) else 0 := by
      unfold umean
      rw [cL, cW, ← sum_div]
      push_cast
      rw [div_div, pow_succ, show ((255 : ℚ) ^ M.card * 255 * 8 ^ s) = (255 ^ M.card * 8 ^ s) * 255 by ring, ← mul_assoc,
        div_mul_cancel₀ _ (by positivity), sum_mul]
      refine sum_le_sum fun r _ => ?_
      rw [sum_mul]
      refine sum_le_sum fun v _ => ?_
      split_ifs
      · exact (le_div_iff₀ (by norm_num)).mp (frZ_le_tw M l r v)
      · rw [zero_mul]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 255 ^ (M.card + 1) * 8 ^ s)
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
end PWS
end

/-! ### `S2795/PairKSLaw.lean` -/
section
/-!
# Counting lemma for the second moment (`KLaw.lean`)

For fixed leaves `r` the number of covered (own words, target word) is `cC (open levels) (own signatures per distance)`. Its square is therefore
summed over the leaves in product form: own signatures times other signatures, one term for each set of open levels.
-/
namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le W4 W4_open W4p WL WL_eq Wd base_ok cC card_wd cks_spec cksq_spec count count2 countQ countW covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gps_sum gpt_wd gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nu_gpt okS one oq_eq own2 ownRound ownRound_self own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sliceR_sound step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tw two_moments wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
section
attribute [local instance 10] Classical.propDecidable

/-- Words of one own signature per distance class. -/
def W4 (a b c : ℕ) : Fin 4 → ℕ := ![wd 0 a b c, wd 1 a b c, wd 2 a b c, Tc a b c]

theorem own_cls (a b c : ℕ) (l x : Leaf) : ∑ w, ind (okS ![a, b, c] l x w) = W4 a b c (cls l x) := by
  rw [own_leaf]
  by_cases h : x = l
  · subst h
    have : agree 3 x x := rfl
    rw [if_pos this, show cls x x = 3 from if_pos rfl]; rfl
  · obtain ⟨h4, h3, h2, h1⟩ := dvl_agree l x (Ne.symm h)
    have e := cls_ne l x h
    simp only [h3, h2, h1, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    generalize cls l x = k at e
    generalize dvl l x = d at e h4
    subst e
    fin_cases k <;> simp [W4, wd] at h4 ⊢ <;> congr

/-! ### Own signatures: sums over functions by number of values per class -/

/-! ### Other signatures: the set of open levels -/

/-! ### The second moment -/
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Covered (own words, target word), if the other signatures leave the levels `S` open and `k j` own signatures have distance class `j`. -/
noncomputable def cC (S : Finset (Fin 3)) (k : Fin 4 → ℕ) : ℤ := ∑ a ∈ range 10, ∑ b ∈ range 10, ∑ c ∈ range 8,
  if fl a b c ⊆ S then nu (fun a b c => (gT a b c : ℤ)) a b c * ∏ j, (W4 a b c j : ℤ) ^ k j else 0

/-- **Fixed leaves.** -/
theorem fixR (M : Finset Z) (l : Leaf) (r : Z → Leaf) : ∑ v : M → Wd, (tw M l r v : ℤ) =
    cC (opn l fun i : {i // i ∉ M} => r i) (cnt l fun i : M => r i) := by
  have c0 : ∀ v, tau M l r v 0 ≤ 9 := fun v => tau_cap M l r v 0
  have c1 : ∀ v, tau M l r v 1 ≤ 9 := fun v => tau_cap M l r v 1
  have c2 : ∀ v, tau M l r v 2 ≤ 7 := fun v => tau_cap M l r v 2
  have e : ∀ v, (tw M l r v : ℤ) = (fun a b c => (gT a b c : ℤ)) (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) := fun v =>
    congrArg Nat.cast (if_pos ⟨Nat.lt_succ_of_le (c0 v), Nat.lt_succ_of_le (c1 v), Nat.lt_succ_of_le (c2 v)⟩ : gT _ _ _ = tw M l r v).symm
  simp_rw [e, fun v => mob (fun a b c => (gT a b c : ℤ)) (n0 := 10) (n1 := 10) (n2 := 8) (fun b c => by simp [gT]) (fun a c => by simp [gT])
    (fun a b => by simp [gT]) ((c0 v).trans (by norm_num : 9 ≤ 10)) ((c1 v).trans (by norm_num : 9 ≤ 10)) ((c2 v).trans (by norm_num : 7 ≤ 8))]
  unfold cC
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at ha hb hc
  rw [← mul_sum]
  let t : Fin 3 → ℕ := ![a, b, c]
  have ht : ∀ j, t j ≤ cp j + 1 := fun j => by fin_cases j <;> simp [t, cp] <;> omega
  have hF : (∀ j ∈ (univ.filter fun j => t j ≤ cp j), ¬ ∀ x ∈ Dl l j, ∃ i : {i : Z // i ∉ M}, r i = x) ↔
      fl a b c ⊆ opn l fun i : {i // i ∉ M} => r i := by
    simp only [opn, subset_iff, mem_filter, mem_univ, true_and, fl, t]
  have e2 : ∀ v : M → Wd, ind (tau M l r v 0 ≤ a) * ind (tau M l r v 1 ≤ b) * ind (tau M l r v 2 ≤ c) =
      (∏ i : M, ind (okS t l (r i) (v i))) * ind (fl a b c ⊆ opn l fun i : {i // i ∉ M} => r i) := fun v => by
    have h := tau_le M l r v t ht
    rw [← ind_and, ← ind_and, ind_iff (show _ ↔ ∀ j, tau M l r v j ≤ t j by
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp [t, and_assoc]), ind_iff h, ind_and, ind_all, ind_iff hF]
  simp_rw [e2, ← sum_mul]
  have e3 : ∑ v : M → Wd, ∏ i : M, ind (okS t l (r i) (v i)) = ∏ j, (W4 a b c j : ℤ) ^ cnt l (fun i : M => r i) j := by
    rw [← prod_cnt l (fun i : M => r i) fun j => (W4 a b c j : ℤ)]
    simp_rw [← own_cls]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [e3]
  split_ifs with h
  · rw [ind_t h, mul_one]
  · rw [ind_f h, mul_zero, mul_zero]

/-- Own part of the second moment for the open levels `S`. -/
noncomputable def DW (l : Leaf) (w : Leaf → ℤ) (n : ℕ) (S : Finset (Fin 3)) : ℤ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1), ∑ k ∈ range (n - i - j + 1), ((n.choose i * (n - i).choose j * (n - i - j).choose k : ℕ) : ℤ) *
    (cC S ![i, j, k, n - i - j - k] ^ 2 * (uc l w 0 ^ i * (uc l w 1 ^ j * (uc l w 2 ^ k * uc l w 3 ^ (n - i - j - k)))))

/-- **Counting lemma for the second moment**, any weight per leaf. -/
theorem countQ (M : Finset Z) (l : Leaf) (w : Leaf → ℤ) : ∑ r : Z → Leaf, (∑ v : M → Wd, (tw M l r v : ℤ)) ^ 2 * ∏ i, w (r i) =
    ∑ S, DW l w M.card S * EW l w (Fintype.card Z - M.card) S := by
  have e1 : ∀ r : Z → Leaf, (∑ v : M → Wd, (tw M l r v : ℤ)) ^ 2 * ∏ i, w (r i) = ∑ S,
      (cC S (cnt l fun i : M => r i) ^ 2 * ∏ i : M, w (r i)) *
        ((if opn l (fun i : {i // i ∉ M} => r i) = S then 1 else 0) * ∏ i : {i // i ∉ M}, w (r i)) := fun r => by
    rw [fixR, prod_split M, sum_eq_single (opn l fun i : {i // i ∉ M} => r i) (fun S _ hS => by rw [if_neg hS.symm]; ring)
      (fun h => absurd (mem_univ _) h), if_pos rfl]
    ring
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have e2 := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) fun _ : Z => Leaf)
    (fun r => (cC S (cnt l fun i : M => r i) ^ 2 * ∏ i : M, w (r i)) *
        ((if opn l (fun i : {i // i ∉ M} => r i) = S then 1 else 0) * ∏ i : {i // i ∉ M}, w (r i)))
    (fun q => (cC S (cnt l q.1) ^ 2 * ∏ i, w (q.1 i)) * ((if opn l q.2 = S then 1 else 0) * ∏ i, w (q.2 i))) fun r => rfl
  rw [e2, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  have h1 := sum_cnt (F := M) l w fun k => cC S k ^ 2
  rw [Fintype.card_coe] at h1
  have h2 := foreignE (F := {i // i ∉ M}) l S w
  rw [Fintype.card_subtype_compl, Fintype.card_coe] at h2
  refine (sum_congr rfl fun x _ => congrArg _ h2).trans ?_
  rw [← sum_mul, h1]
  rfl
end
end PWS
end

/-! ### `S2795/PairKSProg.lean` -/
section
/-!
# The second-moment law as a kernel program (`KProg.lean`)

As `DProg`, with the square of the number of covered words per choice of leaves.
-/
namespace PWD
open P512D hiding RCS cks cksq gps gpt kdC ksC tcp tjC
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open PD0 (fn fn1 fn2 fn3)
open P512L (zp al fil)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo tab)

noncomputable def cksq (V Y d : ℕ) (A F : List (List ℕ)) (s : ℕ) (R : List (List ℕ)) : Bool :=
  fn (Nat.pow 8 s) fun E =>
  cond (al 8 fun a => cond (Nat.ble a s) (fn (Nat.sub s a) fun b => fn (zp A F a b) fun z =>
      fn (Nat.mul (Nat.pow (Nat.pow 255 (Nat.succ a)) 2) E) fun D => fn (Nat.add (Nat.mul 3 (Nat.sub (cond (Nat.ble s 8) s 8) a)) d) fun i => ckz V Y s a i D z R) true)
    (cond (Nat.ble 8 s) (fn (Nat.pow (Nat.add (Nat.add Y V) 6) s) fun z => ckz V Y s 8 d E z R) true) false
/-- All splits of up to 7 own signatures. -/
noncomputable def RCS : List (List (List ℕ)) := fn2 gps fun G => fn3 (tab 8 fun S => fil S G) fun LL => tab 8 fun a => rcs LL a
/-- **The check** for a second leaf that parts at level `d`: the literal `K` bounds the second moments for all loads up to `q`. -/
noncomputable def ksC (W q d : ℕ) (K : List (List (List ℕ))) : Bool :=
  fn (Nat.pow 2 W) fun V => fn (Nat.pow V 32) fun Y => fn3 RCS fun RC => fn2 (oq RC V Y d) fun A =>
  fn2 (pwr V Y q) fun PW => fn2 (fr PW q d) fun F0 => fn2 (exN F0 q) fun F =>
  al (Nat.succ q) fun s => fn2 (get [] K s) fun R => cksq V Y d A F s R
end PWD
end

/-! ### `S2795/PairKSSound.lean` -/
section
/-!
# The kernel check proves the second-moment law (`KSound.lean`)
-/
namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le W4 W4_open W4p WL WL_eq Wd base_ok cC card_wd cks_spec cksq_spec count count2 countQ countW covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gps_sum gpt_wd gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nu_gpt okS one oq_eq own2 ownRound ownRound_self own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sliceR_sound step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tw two_moments wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open Finset
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_prod mean_sib mean_sq mean_two meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT start_ok sum_if t1 t2 t3 tN tNQ tN_U tabC u0 u0_le u1 u1_le u2 u2_le u_sib w14
open PWL
open P512D hiding RCS cks cksq gps gpt kdC ksC sqC tcp tjC
open PWD
open PD0 hiding cnt
open PDW
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab ac get_tab get_eq ac_eq fo_eq sumR)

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
      (255 ^ (a + 1)) ^ 2 * 8 ^ s * (get 0 (get [] R x) y / (2 ^ 128) ^ (3 * (min s 8 - a) + d) % 2 ^ 128)) ∧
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
      (255 ^ (a + 1)) ^ 2 * 8 ^ s * (at3' K s x y / (2 ^ 128) ^ (3 * (min s 8 - a) + d) % 2 ^ 128)) ∧
    (8 ≤ s → slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ s) (32 * x + y) * 2 ^ 40 ≤ 8 ^ s * (at3' K s x y / (2 ^ 128) ^ d % 2 ^ 128)) := by
  unfold ksC at h
  rw [fn_eq, fn_eq, fn3_eq, RCS_eq, fn2_eq, fn2_eq, fn2_eq, fn2_eq] at h
  have h1 := al_iff h s (Nat.lt_succ_of_le hs)
  rw [fn2_eq] at h1
  exact cksq_spec h1 hxy

/-- **The second-moment law holds for the literal `K`** if the three closed checks pass. -/
theorem ks_ok {W q : ℕ} {K : List (List (List ℕ))} (hq : q < 32) (hW : 8 ^ q * (255 ^ 8) ^ 2 < 2 ^ W) (hc : ∀ d < 3, ksC W q d K = true) :
    KSOK q (kdQ K) := by
  intro Z _ _ M l m x y hlm hZ hxy
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card Z = s := ⟨_, rfl⟩
  rw [hs] at hZ hxy ⊢
  have hMs : M.card ≤ s := hs ▸ card_le_univ M
  obtain ⟨c1, c2⟩ := ksC_spec (hc _ (dvl_agree l m hlm).1) hZ hxy
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hs]
  have cW : Fintype.card (M → Wd) = 255 ^ M.card := by rw [Fintype.card_fun, card_wd, Fintype.card_coe]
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
    have tws : ∀ r : Z → Leaf, ∑ v : M → Wd, tw M l r v ≤ 255 ^ 8 := fun r => by
      refine (sum_le_sum fun v _ => (Tc_le _ _ _ : tw M l r v ≤ 255)).trans ?_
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
        (umean (M → Wd) fun v => frZ M l r v) ^ 2 else 0) * ((255 ^ (M.card + 1)) ^ 2 * 8 ^ s) ≤
        ∑ r : Z → Leaf, if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then
          (∑ v : M → Wd, (tw M l r v : ℚ)) ^ 2 else 0 := by
      rw [umean, cL]
      push_cast
      rw [mul_comm (((255 : ℚ) ^ (M.card + 1)) ^ 2), ← mul_assoc, div_mul_cancel₀ _ (by positivity), sum_mul]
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
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < (255 ^ (M.card + 1)) ^ 2 * 8 ^ s)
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
end PWS
end

/-! ### `S2795/PairTJLaw.lean` -/
section
/-!
# Joint counting lemma for two owners at one leaf (`TjLaw.lean`)

A level counts as covered by the group if all its leaves are hit by any signature, own ones included: an own signature at the level covers it
anyway. So both owners see the same open levels, and after inclusion-exclusion over the leaves that are missed the sum is a product over signatures.
-/
namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le W4 W4_open W4p WL WL_eq Wd base_ok cC card_wd cks_spec cksq_spec count count2 countQ countW covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gps_sum gpt_wd gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nu_gpt okS one oq_eq own2 ownRound ownRound_self own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sliceR_sound step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tw two_moments wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem W4_open {a b c : ℕ} {d : Fin 3} (h : d ∈ fl a b c) : W4 a b c d.castSucc = 0 := by
  have h := (mem_filter.mp h).2
  fin_cases d <;> simp [W4, wd, cp] at h ⊢ <;> omega

/-- Weight of the open levels `S` for one grid point. -/
noncomputable def kap (p : ℕ × ℕ × ℕ) (S : Finset (Fin 3)) : ℤ :=
  if fl p.1 p.2.1 p.2.2 ⊆ S then nu (fun a b c => (gT a b c : ℤ)) p.1 p.2.1 p.2.2 else 0

/-- **Fixed leaves**: the open levels are those that the whole group leaves open. -/
theorem fixA (M : Finset Z) (l : Leaf) (r : Z → Leaf) : ∑ v : M → Wd, (tw M l r v : ℤ) =
    ∑ p ∈ grd, kap p (opn l r) * ∏ i ∈ M, (W4 p.1 p.2.1 p.2.2 (cls l (r i)) : ℤ) := by
  rw [fixR, grd, sum_product]
  simp_rw [sum_product]
  unfold cC
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [← prod_cnt l (fun i : M => r i) fun j => (W4 a b c j : ℤ), prod_coe_sort M fun i => (W4 a b c (cls l (r i)) : ℤ)]
  unfold kap
  dsimp only
  have sb : opn l r ⊆ opn l fun i : {i // i ∉ M} => r i := fun d hd => by
    simp only [opn, mem_filter, mem_univ, true_and] at hd ⊢
    exact fun h => hd fun x hx => let ⟨i, hi⟩ := h x hx; ⟨i.1, hi⟩
  by_cases h1 : fl a b c ⊆ opn l r
  · rw [if_pos h1, if_pos (h1.trans sb)]
  · rw [if_neg h1, zero_mul]
    split_ifs with h2
    · obtain ⟨d, hd, hn⟩ := not_subset.mp h1
      have h3 := h2 hd
      simp only [opn, mem_filter, mem_univ, true_and, not_not] at hn h3
      push Not at h3
      obtain ⟨x, hx, hx'⟩ := h3
      obtain ⟨i, hi⟩ := hn x hx
      have hM : i ∈ M := by by_contra h'; exact hx' ⟨i, h'⟩ hi
      rw [prod_eq_zero hM, mul_zero]
      rw [hi, (cls_Dl l x d).mp hx, W4_open hd]; rfl
    · rfl

/-! ### Open levels of a whole group, one weight function per signature -/

/-! ### The joint sum -/

end
end PWS
end

/-! ### `S2795/PairTJProg.lean` -/
section
/-!
# The joint law of two owners as a kernel program (`TjProg.lean`)

Term `n < 240`: open levels `n / 30`, missed leaves per level `n % 30 / 6`, `n % 6 / 2`, `n % 2`. An owner load 8 stands for all loads above 7 and has
factor 1. Slot `x` (`W` bits) of a packed number holds the sum over the outcomes with `x` hits at the target leaf.
-/
namespace PWD
open P512D hiding RCS cks cksq gps gpt kdC ksC tcp tjC
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open PD0 (fn fn1 fn2 fn3)
open P512L (al fil)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo tab)

noncomputable def tcp (TL : List (List (List ℕ))) (PW TJ : List (List ℕ)) (X q a b : ℕ) : Bool :=
  fn1 (tG TL a b 1) fun GP => fn1 (tG TL a b 2) fun GN => al (Nat.succ q) fun s => cond (Nat.ble (Nat.add a b) s)
    (fn1 (get [] PW (Nat.sub (Nat.sub s (dg a)) (dg b))) fun P => fn (Nat.sub (tS GP P) (tS GN P)) fun z =>
      fn (Nat.mul (Nat.pow 255 (dw a)) (Nat.mul (Nat.pow 255 (dw b)) (Nat.pow 8 s))) fun D => fn (Nat.pow (Nat.pow 2 192) (P512S.pos2 s a b)) fun I =>
      tcx X a s I D z (get [] TJ s)) true
/-- **The check**: the literal `TJ` bounds the joint law of two owners for all loads up to `q`. -/
noncomputable def tjC (W q : ℕ) (TJ : List (List ℕ)) : Bool :=
  fn (Nat.pow 2 W) fun X => fn2 gps fun G => fn3 (tab 8 fun S => filS S G) fun LS => fn2 (tPN LS X 1) fun AP => fn2 (tPN LS X 2) fun AN =>
  cond (al 240 fun n => fn1 (get [] AP n) fun P => fn1 (get [] AN n) fun N => al 8 fun a => Nat.ble (get 0 N a) (get 0 P a))
    (fn2 (tab 240 (trc AP AN)) fun T => fn3 (tab 8 fun m => fil m T) fun TL => fn2 (tpw X q) fun PW => fn2 TJ fun TJ =>
      al 9 fun a => al 9 fun b => cond (Nat.ble a b) (tcp TL PW TJ X q a b) true) false
end PWD
end

/-! ### `S2795/PairTJSound.lean` -/
section
/-!
# The kernel check proves the joint law of two owners (`TjSound.lean`)
-/
namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le W4 W4_open W4p WL WL_eq Wd base_ok cC card_wd cks_spec cksq_spec count count2 countQ countW covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gps_sum gpt_wd gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nu_gpt okS one oq_eq own2 ownRound ownRound_self own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sliceR_sound step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tw two_moments wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open Finset
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_prod mean_sib mean_sq mean_two meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT start_ok sum_if t1 t2 t3 tN tNQ tN_U tabC u0 u0_le u1 u1_le u2 u2_le u_sib w14
open PWL
open P512D hiding RCS cks cksq gps gpt kdC ksC sqC tcp tjC
open PWD
open PD0 hiding cnt
open PDW
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_const)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab get_tab get_eq fo_eq sumR)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack)

/-- Words of one own signature at a grid point. -/
def W4p (p : ℕ × ℕ × ℕ) : Fin 4 → ℕ := W4 p.1 p.2.1 p.2.2
noncomputable def LSg : List (List (List ℕ)) := tab 8 fun S => filS S gps

/-- One part of the own factor. -/
theorem tow_eq {S : ℕ} (hS : S < 8) (X n a : ℕ) (ha : a < 8) {t : ℕ} (ht : t = 1 ∨ t = 2) :
    ((get 0 (tow (get [] LSg S) X n t) a : ℕ) : ℤ) = ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ z ∈ range 8, if fl x y z ⊆ Sb S then
      ((get 0 (gpt x y z) t : ℕ) : ℤ) * lin4 (n % 30 / 6) (n % 6 / 2) (n % 2) (fun c => W4 x y z c * if c = 3 then (X : ℤ) else 1) ^ a else 0 := by
  unfold tow LSg
  rw [get_tab _ _ ha, get_tab _ _ hS, an_eq, zero_add, filS_sum, gps_sum _ fun e e1 e2 => by rcases ht with rfl | rfl <;> simp [e1, e2], Nat.cast_sum, ← sum800]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  have hx : m / 80 < 10 := by omega
  have hy : m / 8 % 10 < 10 := by omega
  have hz : m % 8 < 8 := by omega
  generalize m / 80 = x at hx ⊢
  generalize m / 8 % 10 = y at hy ⊢
  generalize m % 8 = z at hz ⊢
  obtain ⟨f1, f2⟩ := fc_eq x y z
  rw [show get 0 (gpt x y z) 0 = fc x y z from rfl]
  simp only [land_sub _ f1 S hS, f2]
  split_ifs
  · have w0 := gpt_wd (d := 0) (by norm_num) hx hy hz
    have w1 := gpt_wd (d := 1) (by norm_num) hx hy hz
    have w2 := gpt_wd (d := 2) (by norm_num) hx hy hz
    have w3 : get 0 (gpt x y z) 3 = Tc x y z := TT_eq hx hy hz
    unfold tli
    rw [show get 0 (gpt x y z) 5 = _ from w0, show get 0 (gpt x y z) 6 = _ from w1, show get 0 (gpt x y z) 7 = _ from w2, w3]
    unfold lin4
    simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq, Nat.sub_eq, ndv, nmd, W4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    simp
  · rfl

noncomputable def APg (X t : ℕ) : List (List ℕ) := tPN LSg X t
/-- Factor of term `n` for owner load `a`. -/
noncomputable def Fa (X n a : ℕ) : ℕ := get 0 (trc (APg X 1) (APg X 2) n) (a + 3)
/-- The positive parts are not below the negative parts. -/
def PNok (X : ℕ) : Prop := ∀ n < 240, ∀ a < 8, get 0 (get [] (APg X 2) n) a ≤ get 0 (get [] (APg X 1) n) a

theorem Fa_get (X n a : ℕ) : Fa X n a = get 0 (tab 9 fun a => cond (Nat.beq a 8) 1 (Nat.sub (get 0 (get [] (APg X 1) n) a) (get 0 (get [] (APg X 2) n) a))) a := rfl
theorem Fa8 (X n : ℕ) : Fa X n 8 = 1 := by
  rw [Fa_get, get_tab _ _ (by norm_num)]; rfl

theorem Fa_eq {X : ℕ} (h : PNok X) {n a : ℕ} (hn : n < 240) (ha : a < 8) :
    (Fa X n a : ℤ) = facS grd kap W4p X a (Sb (n / 30)) (n % 30 / 6) (n % 6 / 2) (n % 2) := by
  have h1 : Fa X n a = get 0 (get [] (APg X 1) n) a - get 0 (get [] (APg X 2) n) a := by
    rw [Fa_get, get_tab _ _ (by omega), cond_beq, if_neg (by omega)]; rfl
  rw [h1, Nat.cast_sub (h n hn a ha)]
  unfold APg tPN
  have hS : n / 30 < 8 := by omega
  rw [get_tab _ _ hn, get_tab _ _ hn]
  simp only [ndv]
  rw [tow_eq hS X n a ha (Or.inl rfl), tow_eq hS X n a ha (Or.inr rfl)]
  unfold facS grd
  rw [sum_product, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold kap W4p
  rw [nu_gpt]
  split_ifs <;> ring

/-! ### Sum over the terms -/

noncomputable def TLg (X : ℕ) : List (List (List ℕ)) := tab 8 fun m => fil m (tab 240 (trc (APg X 1) (APg X 2)))

theorem tS_eq (X q a b c t : ℕ) (hc : c ≤ q) : tS (tG (TLg X) a b t) (get [] (tpw X q) c) =
    ∑ n ∈ range 240, get 0 (trc (APg X 1) (APg X 2) n) t * (Fa X n a * Fa X n b) * (X + (7 - tms n)) ^ c := by
  unfold tS
  rw [an8]
  have e : ∀ m ∈ range 8, Nat.mul (get 0 (tG (TLg X) a b t) m) (get 0 (get [] (tpw X q) c) m) = ∑ n ∈ range 240,
      if tms n = m then get 0 (trc (APg X 1) (APg X 2) n) t * (Fa X n a * Fa X n b) * (X + (7 - m)) ^ c else 0 := fun m hm => by
    rw [mem_range] at hm
    unfold tG tpw TLg
    rw [get_tab _ _ hm, get_tab _ _ hm, get_tab _ _ (Nat.lt_succ_of_le hc), get_tab _ _ hm, an_eq, zero_add, fil_sum, tab_sum, Nat.mul_eq, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [show get 0 (trc (APg X 1) (APg X 2) n) 0 = tms n from rfl, ite_mul, zero_mul]; rfl
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_ite_eq (range 8), if_pos (mem_range.mpr tms_lt)]

noncomputable def zT (X q a b s : ℕ) : ℕ := Nat.sub (tS (tG (TLg X) a b 1) (get [] (tpw X q) (Nat.sub (Nat.sub s (dg a)) (dg b))))
  (tS (tG (TLg X) a b 2) (get [] (tpw X q) (Nat.sub (Nat.sub s (dg a)) (dg b))))

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- One owner: an exact factor below load 8, factor 1 from load 8 on. -/
theorem own_fac {X : ℕ} (h : PNok X) (M : Finset Z) (l : Leaf) : ∃ (M0 : Finset Z) (P : Finset (ℕ × ℕ × ℕ)) (κ : ℕ × ℕ × ℕ → Finset (Fin 3) → ℤ)
    (w : ℕ × ℕ × ℕ → Fin 4 → ℕ) (f : (Z → Leaf) → ℕ), M0 ⊆ M ∧ M0.card = dg (min M.card 8) ∧
      (∀ r, (f r : ℤ) = ∑ p ∈ P, κ p (opn l r) * ∏ i ∈ M0, (w p (cls l (r i)) : ℤ)) ∧
      (∀ r, (umean (M → Wd) fun v => frZ M l r v) * 255 ^ dw (min M.card 8) ≤ f r) ∧ (∀ r, f r ≤ 255 ^ 8) ∧
      ∀ n < 240, (Fa X n (min M.card 8) : ℤ) = facS P κ w X M0.card (Sb (n / 30)) (n % 30 / 6) (n % 6 / 2) (n % 2) := by
  have cW : Fintype.card (M → Wd) = 255 ^ M.card := by rw [Fintype.card_fun, card_wd, Fintype.card_coe]
  rcases Nat.lt_or_ge M.card 8 with ha | ha
  · refine ⟨M, grd, kap, W4p, fun r => ∑ v : M → Wd, tw M l r v, Subset.rfl, ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun n hn => ?_⟩
    · rw [min_eq_left ha.le, dg_eq, if_neg (by omega)]
    · rw [Nat.cast_sum]; exact fixA M l r
    · rw [min_eq_left ha.le, dw_eq, if_neg (by omega)]
      unfold umean
      rw [cW, pow_succ, ← mul_assoc]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity), sum_mul]
      exact sum_le_sum fun v _ => (le_div_iff₀ (by norm_num)).mp (frZ_le_tw M l r v)
    · refine (sum_le_sum fun v _ => (Tc_le _ _ _ : tw M l r v ≤ 255)).trans ?_
      rw [sum_const, card_univ, cW, smul_eq_mul, ← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · rw [min_eq_left ha.le, Fa_eq h hn ha]
  · refine ⟨∅, {(0, 0, 0)}, fun _ _ => 1, fun _ _ => 1, fun _ => 1, empty_subset _, ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun n hn => ?_⟩
    · rw [min_eq_right ha]; rfl
    · simp
    · rw [min_eq_right ha, dw_eq, if_pos rfl, pow_zero, mul_one, Nat.cast_one]
      exact (umean_mono fun v => frZ_le_one M l r v).trans_eq (umean_const _ 1)
    · norm_num
    · rw [min_eq_right ha, Fa8]; simp [facS]

/-- What the check says. -/
theorem tjC_spec {W q : ℕ} {TJ : List (List ℕ)} (h : tjC W q TJ = true) : PNok (2 ^ W) ∧ ∀ a b s x, a ≤ b → b ≤ 8 → a + b ≤ s → s ≤ q → x ≤ s → a + x ≠ 0 →
    slot W (zT (2 ^ W) q a b s) x * 2 ^ 40 ≤ 255 ^ dw a * (255 ^ dw b * 8 ^ s) * slot 192 (nth 0 (nth [] TJ s) x) (pos2 s a b) := by
  unfold tjC at h
  rw [fn_eq, fn2_eq, fn3_eq, fn2_eq, fn2_eq] at h
  have h' := (Bool.cond_false_right _ _).symm.trans h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h'
  refine ⟨fun n hn a ha => ?_, fun a b s x hab hb hs hq hx hax => ?_⟩
  · have h3 := al_iff h1 n hn
    rw [fn1_eq, fn1_eq] at h3
    exact Nat.le_of_ble_eq_true (al_iff h3 a ha)
  · rw [fn2_eq, fn3_eq, fn2_eq, fn2_eq] at h2
    have h3 := al_iff (al_iff h2 a (by omega)) b (by omega)
    rw [cond_ble, if_pos hab] at h3
    unfold tcp at h3
    rw [fn1_eq, fn1_eq] at h3
    have h4 := al_iff h3 s (Nat.lt_succ_of_le hq)
    rw [cond_ble, if_pos (show Nat.add a b ≤ s from hs), fn1_eq, fn_eq, fn_eq, fn_eq] at h4
    unfold tcx at h4
    rw [fn_eq] at h4
    have h5 := al_iff h4 x (Nat.lt_succ_of_le hx)
    rw [cond_beq, if_neg (show ¬ Nat.add a x = 0 from hax)] at h5
    exact Nat.le_of_ble_eq_true h5

/-- The program computes the joint sum. -/
theorem zT_eq {X q a b s : ℕ} (hs : Fintype.card Z = s) (hq : s ≤ q) {M M' : Finset Z} (hM : Disjoint M M') (l : Leaf) (hMa : M.card = dg a) (hMb : M'.card = dg b)
    {P P' : Finset (ℕ × ℕ × ℕ)} {κ κ' : ℕ × ℕ × ℕ → Finset (Fin 3) → ℤ} {w w' : ℕ × ℕ × ℕ → Fin 4 → ℕ} {f f' : (Z → Leaf) → ℕ}
    (hf : ∀ r, (f r : ℤ) = ∑ p ∈ P, κ p (opn l r) * ∏ i ∈ M, (w p (cls l (r i)) : ℤ))
    (hf' : ∀ r, (f' r : ℤ) = ∑ p ∈ P', κ' p (opn l r) * ∏ i ∈ M', (w' p (cls l (r i)) : ℤ))
    (hF : ∀ n < 240, (Fa X n a : ℤ) = facS P κ w X M.card (Sb (n / 30)) (n % 30 / 6) (n % 6 / 2) (n % 2))
    (hF' : ∀ n < 240, (Fa X n b : ℤ) = facS P' κ' w' X M'.card (Sb (n / 30)) (n % 30 / 6) (n % 6 / 2) (n % 2)) :
    zT X q a b s = ∑ r : Z → Leaf, f r * f' r * X ^ (univ.filter fun i => r i = l).card := by
  have j := joint P P' κ κ' w w' M M' hM l (X : ℤ)
  simp_rw [← hf, ← hf'] at j
  rw [sum_Sb, ← sum240 fun S i j k => eC (Sb S) i j k * (facS P κ w X M.card (Sb S) i j k * facS P' κ' w' X M'.card (Sb S) i j k *
    lin4 i j k (fun c => if c = 3 then (X : ℤ) else 1) ^ (Fintype.card Z - M.card - M'.card)), hs, hMa, hMb] at j
  have e : (∑ r : Z → Leaf, (f r : ℤ) * f' r * (X : ℤ) ^ (univ.filter fun i => r i = l).card) =
      ((tS (tG (TLg X) a b 1) (get [] (tpw X q) (s - dg a - dg b)) : ℕ) : ℤ) - (tS (tG (TLg X) a b 2) (get [] (tpw X q) (s - dg a - dg b)) : ℕ) := by
    rw [j, tS_eq _ _ _ _ _ _ (by omega), tS_eq _ _ _ _ _ _ (by omega), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    have t := tc_chk n hn
    rw [← get_eq, ← get_eq] at t
    rw [← hMa, ← hMb, ← hF n hn, ← hF' n hn, ← t, hMa, hMb, show get 0 (trc (APg X 1) (APg X 2) n) 1 = get 0 TCP n from rfl,
      show get 0 (trc (APg X 1) (APg X 2) n) 2 = get 0 TCN n from rfl]
    have l4 : lin4 (n % 30 / 6) (n % 6 / 2) (n % 2) (fun c => if c = 3 then (X : ℤ) else 1) = ((X + (7 - tms n) : ℕ) : ℤ) := by
      have : 7 - tms n = (4 - n % 30 / 6) + (2 - n % 6 / 2) + (1 - n % 2) := by
        unfold tms; simp only [Nat.add_eq, ndv, nmd]; omega
      rw [this]
      unfold lin4
      simp only [Nat.cast_add, if_true, mul_one, show ((0 : Fin 4) = 3) = False by simp, show ((1 : Fin 4) = 3) = False by simp, show ((2 : Fin 4) = 3) = False by simp, if_false]
      ring
    rw [l4]
    push_cast; ring
  unfold zT
  simp only [Nat.sub_eq]
  have e' : ((∑ r : Z → Leaf, f r * f' r * X ^ (univ.filter fun i => r i = l).card : ℕ) : ℤ) = _ := Eq.trans (by push_cast; rfl) e
  omega

/-- The law for `M` with the smaller load. -/
theorem tj_le {W q : ℕ} {TJ : List (List ℕ)} (hW : 8 ^ q * (255 ^ 8 * 255 ^ 8) < 2 ^ W) (hc : tjC W q TJ = true) (M M' : Finset Z) (l : Leaf) (x : ℕ)
    (hM : Disjoint M M') (hZ : Fintype.card Z ≤ q) (hx : x ≤ Fintype.card Z) (hab : min M.card 8 ≤ min M'.card 8) :
    (umean (Z → Leaf) fun r => if (univ.filter fun i => r i = l).card = x then
      (umean (M → Wd) fun v => frZ M l r v) * (umean (M' → Wd) fun v => frZ M' l r v) else 0) ≤
      (slot 192 (nth 0 (nth [] TJ (Fintype.card Z)) x) (pos2 (Fintype.card Z) M.card M'.card) : ℕ) / 2 ^ 40 := by
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card Z = s := ⟨_, rfl⟩
  have hMs : M.card + M'.card ≤ s := by rw [← hs, ← card_union_of_disjoint hM]; exact card_le_univ _
  rw [hs] at hZ hx ⊢
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hs]
  have m0 : ∀ (N : Finset Z) (r : Z → Leaf), 0 ≤ umean (N → Wd) fun v => frZ N l r v := fun N r => by
    unfold umean; exact div_nonneg (sum_nonneg fun v _ => frZ_nonneg N l r v) (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  by_cases hax : min M.card 8 + x = 0
  · refine le_trans (le_of_eq ?_) (Nat.cast_nonneg _)
    rw [mul_eq_zero]; left
    rw [umean, sum_eq_zero fun r _ => ?_, zero_div]
    split_ifs with h
    · rw [mul_eq_zero]; left
      rw [umean, sum_eq_zero fun v _ => ?_, zero_div]
      refine frZ_zero M l r v ?_
      rintro (h' | ⟨i, hi⟩)
      · have := card_pos.mpr h'; omega
      · have : 0 < (univ.filter fun i => r i = l).card := card_pos.mpr ⟨i, by simpa using hi⟩
        omega
    · rfl
  obtain ⟨pn, sp⟩ := tjC_spec hc
  have spec := sp (min M.card 8) (min M'.card 8) s x hab (min_le_right _ _) (by omega) hZ hx hax
  obtain ⟨N, P, κ, w, f, n1, n2, n3, n4, n5, n6⟩ := own_fac pn M l
  obtain ⟨N', P', κ', w', f', k1, k2, k3, k4, k5, k6⟩ := own_fac pn M' l
  have hp : pos2 s (min M.card 8) (min M'.card 8) = pos2 s M.card M'.card := by unfold pos2; simp only [min_assoc, min_self]
  rw [hp, zT_eq hs hZ (disjoint_of_subset_left n1 (disjoint_of_subset_right k1 hM)) l n2 k2 n3 k3 n6 k6,
    slot1 (fun r => f r * f' r) (fun r => (univ.filter fun i => r i = l).card) (fun r => hs ▸ card_le_univ _) ?_ hx] at spec
  swap
  · refine lt_of_le_of_lt ((sum_le_sum fun r _ => Nat.mul_le_mul (n5 r) (k5 r)).trans ?_) hW
    rw [sum_const, card_univ, cL, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hZ)
  generalize dw (min M.card 8) = da at *
  generalize dw (min M'.card 8) = db at *
  have spec' := (Nat.cast_le (α := ℚ)).mpr spec
  push_cast at spec'
  have main : (umean (Z → Leaf) fun r => if (univ.filter fun i => r i = l).card = x then
      (umean (M → Wd) fun v => frZ M l r v) * (umean (M' → Wd) fun v => frZ M' l r v) else 0) * (255 ^ da * (255 ^ db * 8 ^ s)) ≤
      ∑ r : Z → Leaf, if (univ.filter fun i => r i = l).card = x then (f r : ℚ) * f' r else 0 := by
    rw [umean, cL]
    push_cast
    rw [show ((255 : ℚ) ^ da * (255 ^ db * 8 ^ s)) = 8 ^ s * (255 ^ da * 255 ^ db) by ring, ← mul_assoc, div_mul_cancel₀ _ (by positivity), sum_mul]
    refine sum_le_sum fun r _ => ?_
    split_ifs
    · rw [mul_mul_mul_comm]
      exact mul_le_mul (n4 r) (k4 r) (mul_nonneg (m0 M' r) (by positivity)) (Nat.cast_nonneg _)
    · rw [zero_mul]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 255 ^ da * (255 ^ db * 8 ^ s))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right main (by positivity : (0 : ℚ) ≤ 2 ^ 40)).trans ?_)
  · exact le_of_eq (by ring)
  · exact spec'

/-- **The joint law of two owners holds for the literal `TJ`** if the closed check passes. -/
theorem tj_ok {W q : ℕ} {TJ : List (List ℕ)} (hW : 8 ^ q * (255 ^ 8 * 255 ^ 8) < 2 ^ W) (hc : tjC W q TJ = true) : TJOK q (tjQ TJ) := by
  intro Z _ _ M M' l x hM hZ hx
  have hMs : M.card + M'.card ≤ Fintype.card Z := by rw [← card_union_of_disjoint hM]; exact card_le_univ _
  unfold tjQ
  rw [show M.card + M'.card + (Fintype.card Z - M.card - M'.card) = Fintype.card Z by omega]
  rcases le_total (min M.card 8) (min M'.card 8) with h | h
  · exact tj_le hW hc M M' l x hM hZ hx h
  · have := tj_le hW hc M' M l x hM.symm hZ hx h
    have hp : pos2 (Fintype.card Z) M'.card M.card = pos2 (Fintype.card Z) M.card M'.card := by unfold pos2; rw [min_comm, max_comm]
    rw [hp] at this
    simpa only [mul_comm] using this
end
end PWS
end

/-! ### `S2795/PairK2Law.lean` -/
section
/-!
# Local law of two targets with one owner at the same leaf (`K2Law.lean`)

Both targets have the same thresholds, so the law is the mean of the squared coverage: the proved one-leaf count `zN_eq` with exponent 2 and no score
(`B = 1`). Slot `x` (`W` bits) of `zN 2 1 (2 ^ W)` holds the sum of `T ^ 2` over the outcomes with `x` hits and `T` covered words.
-/
namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le W4 W4_open W4p WL WL_eq Wd base_ok cC card_wd cks_spec cksq_spec count count2 countQ countW covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gps_sum gpt_wd gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nu_gpt okS one oq_eq own2 ownRound ownRound_self own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sliceR_sound step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tw two_moments wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open Finset
open P512L (own frn zp fil al)
open PWL (TT gt pts)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_const)
open ShrincsGolfCandidate.M167_2832.SplitLocal (fN f2 f3 fN_eq f2_eq f3_eq mp tab)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)

/-- **The check**: the literal `K` bounds the same-leaf law for all loads up to `q`. -/
noncomputable def k2C (W q : ℕ) (K : List (List ℕ)) : Bool :=
  fN (Nat.pow 2 W) fun Y => f3 (mp (mp (mp (gt 2 1))) TT) fun G => f2 (pts G Y) fun L => f3 (tab 8 fun S => fil S L) fun LL =>
  f2 (own LL 1) fun AP => f2 (own LL 2) fun AN => f2 (frn q Y) fun F => al (Nat.succ q) fun s => fN (Nat.pow 8 s) fun E =>
  cond (al 8 fun a => cond (Nat.ble a s) (fN (Nat.sub s a) fun b => fN (Nat.sub (zp AP F a b) (zp AN F a b)) fun z =>
      fN (Nat.mul (Nat.pow 255 (Nat.add a 2)) E) fun D => k2x Y s a (Nat.sub (cond (Nat.ble s 8) s 8) a) D z (nth [] K s)) true)
    (cond (Nat.ble 8 s) (fN (Nat.pow (Nat.add Y 7) s) fun z => k2x Y s 8 0 E z (nth [] K s)) true) false

/-- What the check says. -/
theorem k2C_spec {W q : ℕ} {K : List (List ℕ)} (h : k2C W q K = true) {s x : ℕ} (hs : s ≤ q) (hx : x ≤ s) :
    (∀ a < 8, a ≤ s → a + x ≠ 0 → slot W (zN 2 1 (2 ^ W) q a (s - a)) x * 2 ^ 40 ≤ 255 ^ (a + 2) * 8 ^ s * k2s K s x (min s 8 - a)) ∧
    (8 ≤ s → slot W ((2 ^ W + 7) ^ s) x * 2 ^ 40 ≤ 8 ^ s * k2s K s x 0) := by
  unfold k2C at h
  rw [fN_eq, f3_eq, f2_eq, f3_eq, f2_eq, f2_eq, f2_eq] at h
  have h1 := al_iff h s (Nat.lt_succ_of_le hs)
  rw [fN_eq] at h1
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp ((Bool.cond_false_right _ _).symm.trans h1)
  refine ⟨fun a ha has hax => ?_, fun h8 => ?_⟩
  · have h4 := al_iff h2 a ha
    rw [cond_ble, if_pos has, fN_eq, fN_eq, fN_eq, cond_ble] at h4
    have h5 := k2x_spec h4 hx hax
    simp only [Nat.sub_eq, ← Nat.min_def] at h5
    exact h5
  · rw [cond_ble, if_pos h8, fN_eq] at h3
    exact k2x_spec h3 hx (by omega)

theorem gt21 (T : ℕ) : gt 2 1 T = T ^ 2 := by
  rw [gt_eq, one_pow, mul_one]; split_ifs with h <;> simp [h]

section
attribute [local instance 10] Classical.propDecidable

/-- **The same-leaf law holds for the literal `K`** if the closed check passes. -/
theorem k2_ok {W q : ℕ} {K : List (List ℕ)} (hW : 8 ^ q * 255 ^ 9 < 2 ^ W) (hc : k2C W q K = true) : K2OKm q (k2Q K) := by
  intro Z _ _ M l x hZ hx
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card Z = s := ⟨_, rfl⟩
  rw [hs] at hZ hx ⊢
  have hMs : M.card ≤ s := hs ▸ card_le_univ M
  obtain ⟨c1, c2⟩ := k2C_spec hc hZ hx
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hs]
  have cW : Fintype.card (M → Wd) = 255 ^ M.card := by rw [Fintype.card_fun, card_wd, Fintype.card_coe]
  have hH : ∀ r : Z → Leaf, (univ.filter fun i => r i = l).card ≤ s := fun r => hs ▸ card_le_univ _
  unfold k2Q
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
      · rw [frZ_zero M l r v, zero_mul]
        rintro (h' | ⟨i, hi⟩)
        · have := card_pos.mpr h'; omega
        · have : 0 < (univ.filter fun i => r i = l).card := card_pos.mpr ⟨i, by simpa using hi⟩
          omega
      · rfl
    have spec := c1 _ ha hMs hax
    have zz : zN 2 1 (2 ^ W) q M.card (s - M.card) = ∑ p : (Z → Leaf) × (M → Wd), tw M l p.1 p.2 ^ 2 * (2 ^ W) ^ (univ.filter fun i => p.1 i = l).card := by
      rw [zN_eq 2 1 _ M l hs ha hZ, Fintype.sum_prod_type]
      simp only [gt21]; rfl
    rw [zz, slotK2 (fun p : (Z → Leaf) × (M → Wd) => tw M l p.1 p.2 ^ 2) (fun p => (univ.filter fun i => p.1 i = l).card) (fun p => hH p.1) ?_ hx,
      Fintype.sum_prod_type] at spec
    swap
    · refine lt_of_le_of_lt ((sum_le_sum fun p _ => (Nat.pow_le_pow_left (Tc_le _ _ _) 2 : tw M l p.1 p.2 ^ 2 ≤ 255 ^ 2)).trans ?_) hW
      rw [sum_const, card_univ, Fintype.card_prod, cL, cW, smul_eq_mul, mul_assoc, ← pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hZ) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    push_cast at spec'
    have main : (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x then frZ M l r v * frZ M l r v else 0) *
        (255 ^ (M.card + 2) * 8 ^ s) ≤ ∑ r : Z → Leaf, ∑ v : M → Wd, if (univ.filter fun i => r i = l).card = x then (tw M l r v : ℚ) ^ 2 else 0 := by
      unfold umean
      rw [cL, cW, ← sum_div]
      push_cast
      rw [div_div, pow_add, show ((255 : ℚ) ^ M.card * 255 ^ 2 * 8 ^ s) = (255 ^ M.card * 8 ^ s) * 255 ^ 2 by ring, ← mul_assoc,
        div_mul_cancel₀ _ (by positivity), sum_mul]
      refine sum_le_sum fun r _ => ?_
      rw [sum_mul]
      refine sum_le_sum fun v _ => ?_
      split_ifs
      · by_cases h : M.Nonempty ∨ ∃ i, r i = l
        · rw [frZ_tw M l r v h]; exact le_of_eq (by ring)
        · rw [frZ_zero M l r v h, zero_mul, zero_mul]; positivity
      · rw [zero_mul]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 255 ^ (M.card + 2) * 8 ^ s)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right main (by positivity : (0 : ℚ) ≤ 2 ^ 40)).trans ?_)
    · exact le_of_eq (by ring)
    · push_cast
      exact spec'
  · have h8 : 8 ≤ s := ha.trans hMs
    rw [min_eq_right ha, min_eq_right h8, Nat.sub_self]
    have spec := c2 h8
    have gf : (2 ^ W + 7) ^ s = ∑ r : Z → Leaf, 1 * (2 ^ W) ^ (univ.filter fun i => r i = l).card := by
      have e1 := sum_fn (F := Z) fun y : Leaf => if y = l then ((2 ^ W : ℕ) : ℤ) else 1
      simp only [← pow_hits] at e1
      have e2 : (∑ y : Leaf, if y = l then ((2 ^ W : ℕ) : ℤ) else 1) = (2 ^ W : ℕ) + 7 := by
        rw [← add_sum_erase _ _ (mem_univ l), if_pos rfl, sum_congr rfl fun y hy => if_neg (ne_of_mem_erase hy), sum_const,
          card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]; rfl
      rw [e2, hs] at e1
      zify
      simp only [one_mul]
      push_cast at e1
      exact e1.symm
    rw [gf, slotK2 (fun _ : Z → Leaf => 1) (fun r => (univ.filter fun i => r i = l).card) hH ?_ hx] at spec
    swap
    · rw [sum_const, card_univ, cL, smul_eq_mul, mul_one]
      refine lt_of_le_of_lt ?_ hW
      exact (Nat.pow_le_pow_right (by norm_num) hZ).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    push_cast at spec'
    have main : (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x then frZ M l r v * frZ M l r v else 0) *
        8 ^ s ≤ ∑ r : Z → Leaf, if (univ.filter fun i => r i = l).card = x then (1 : ℚ) else 0 := by
      rw [umean, cL]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity)]
      refine sum_le_sum fun r _ => ?_
      split_ifs
      · exact (umean_mono fun v => mul_le_one₀ (frZ_le_one M l r v) (frZ_nonneg M l r v) (frZ_le_one M l r v)).trans_eq (umean_const _ 1)
      · exact (umean_const _ 0).le
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 8 ^ s)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right main (by positivity : (0 : ℚ) ≤ 2 ^ 40)).trans ?_)
    · exact le_of_eq (by ring)
    · push_cast
      exact spec'
end
end PWS
end
