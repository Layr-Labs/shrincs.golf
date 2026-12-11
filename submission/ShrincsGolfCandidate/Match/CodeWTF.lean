import ShrincsGolfCandidate.S2795.PairTSOk
import ShrincsGolfCandidate.Match.CodeWTE
set_option Elab.async false
/-! # Weighted middle code: local laws, part 2 (`CodeWTF.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PairTSProg.lean` -/
section
/-!
# The law of two leaves of one owner as a kernel program (`TProg.lean`)

For one owner load `a` the check sums the weights of the own signatures over all pairs of grid points at the two leaves. Slot `32 x + z` (`W` bits) of
the result holds the product of the covered words, summed over the outcomes with `x` and `z` hits and over the seven second leaves.
-/
namespace PWT
open P512T hiding aq aw cw gl gp ot sp trm tsA ug ugk
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open PD0 (fn fn1 fn2 fn3)
open P512L (g3 fc dP dN al)
open PWL (TT)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo tab)

/-- One grid point: open levels, positive and negative difference, thresholds, words at the three nearest distances. -/
noncomputable def gp (a b c : ℕ) : List ℕ :=
  [fc a b c, Nat.sub (dP TT a b c) (dN TT a b c), Nat.sub (dN TT a b c) (dP TT a b c), a, b, c, cond (Nat.ble a 8) 0 1, cond (Nat.ble b 8) 0 1, cond (Nat.ble c 6) 0 1]
/-- The grid points with positive (`i = 1`) or negative (`i = 2`) difference and open levels `S`. -/
noncomputable def gl (i S : ℕ) : List (List ℕ) := fo (fun k r => fn1 (gp (Nat.div k 80) (Nat.mod (Nat.div k 8) 10) (Nat.mod k 8)) fun e =>
  cond (Nat.beq (get 0 e 0) S) (cond (Nat.beq (get 0 e i) 0) r (e :: r)) r) [] (List.range 800)
/-- Own words at `l` (weight `X`) and at the leaves that part from `l` below level `d`; `t` with the common thresholds `m`, `n`. -/
noncomputable def aw (d X a b c m n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ)
  (Nat.add (Nat.mul (g3 TT a b c) X) (Nat.add (cond (Nat.ble c 6) 0 (g3 TT a b 7)) (cond (Nat.ble b 8) 0 (Nat.mul 2 (g3 TT a 9 7)))))
  (fun d _ => Nat.rec (motive := fun _ => ℕ) (Nat.add (Nat.mul (g3 TT m b c) X) (cond (Nat.ble c 6) 0 (g3 TT m b 7))) (fun _ _ => Nat.mul (g3 TT m n c) X) d) d
/-- Own words at the leaves that part from `l` and `m` above level `d`. -/
noncomputable def cw (d m n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0
  (fun d _ => Nat.rec (motive := fun _ => ℕ) (cond (Nat.ble m 8) 0 1020) (fun _ _ => Nat.add (cond (Nat.ble m 8) 0 1020) (cond (Nat.ble n 8) 0 (Nat.mul 2 (g3 TT m 9 7)))) d) d
noncomputable def aq (d X : ℕ) (e : List ℕ) (m n : ℕ) : ℕ := aw d X (get 0 e 3) (get 0 e 4) (get 0 e 5) m n
/-- Weight of one own signature under the thresholds `e` at `l` and `f` at `m`. -/
noncomputable def ug (d Y V : ℕ) (e f : List ℕ) (m n : ℕ) : ℕ := Nat.add (cw d m n)
  (Nat.add (Nat.mul (get 0 f (Nat.add 6 d)) (aq d Y e m n)) (Nat.mul (get 0 e (Nat.add 6 d)) (aq d V f m n)))
noncomputable def ugk (d Y V a : ℕ) (e f : List ℕ) (c m n : ℕ) : ℕ := fn (ug d Y V e f m n) fun u => Nat.mul c (Nat.pow u a)
noncomputable def trm (d Y V a i j : ℕ) (e f : List ℕ) : ℕ := fn (Nat.mul (get 0 e i) (get 0 f j)) fun c =>
  fn (mi (ka d e) (ka d f)) fun m => fn (mi (kb d e) (kb d f)) (ugk d Y V a e f c m)
/-- Sum over the pairs of two lists. -/
noncomputable def sp (d Y V a i j : ℕ) (L M : List (List ℕ)) : ℕ := ad (fun e => ad (trm d Y V a i j e) M) L
/-- Own signatures, `[d][8 S + T]`: positive (`P`, `N` as given) or negative part (second lists exchanged). -/
noncomputable def ot (Y V a i j : ℕ) (P N P' N' : List (List (List ℕ))) : List (List ℕ) := tab 3 fun d => tab 64 fun k => fn (Nat.div k 8) fun S => fn (Nat.mod k 8) fun T =>
  Nat.add (sp d Y V a 1 i (get [] P S) (get [] P' T)) (sp d Y V a 2 j (get [] N S) (get [] N' T))
/-- **The check for owner load `a < 8`**, all loads up to `q`. -/
noncomputable def tsA (W q a : ℕ) (K : List (List (List ℕ))) : Bool :=
  fn (Nat.pow 2 W) fun V => fn (Nat.pow V 32) fun Y => fn3 (tab 8 fun S => gl 1 S) fun P => fn3 (tab 8 fun S => gl 2 S) fun N =>
  fn2 (ot Y V a 1 2 P N P N) fun OP => fn2 (ot Y V a 2 1 P N N P) fun ON => fn1 (ob CFP CFN OP ON) fun A => fn1 (ob CFP CFN ON OP) fun B =>
  al (Nat.succ q) fun s => cond (Nat.ble a s) (fn (Nat.sub s a) fun b => fn (Nat.sub (zb Y V b A) (zb Y V b B)) fun z =>
    ckt V s a (Nat.sub (cond (Nat.ble s 8) s 8) a) (Nat.mul (Nat.pow 255 (Nat.add a 2)) (Nat.pow 8 s)) z (nth [] K s)) true
end PWT
end

/-! ### `S2795/PairTSLaw.lean` -/
section
/-!
# Two target leaves of one owner: counting lemma (`TLaw.lean`)

The product of the covered words at two leaves is expanded over two grids of thresholds. One own signature has an explicit weight `UU` under both
grid points, the other signatures leave sibling sets open at both leaves (`FF`).
-/
namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC card_wd cks_spec cksq_spec count count2 countQ countT countW cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
section
attribute [local instance 10] Classical.propDecidable

/-! ### One own signature -/

theorem okS_lv (t : Fin 3 → ℕ) (l x : Leaf) (w : Wd) : okS t l x w ↔ (∀ j : Fin 3, t j ≤ cp j → j.val ≠ lv l x) ∧ ∀ j : Fin 3, j.val < lv l x → dig w j < t j := by
  unfold okS
  rw [← forall_and]
  refine forall_congr' fun j => ?_
  have h1 := lv_ok l x ⟨j, by omega⟩
  have h2 := lv_ok l x ⟨j + 1, by omega⟩
  simp only at h1 h2
  rw [h1, h2, Nat.succ_le_iff]
  refine and_congr (imp_congr_right fun _ => ?_) Iff.rfl
  omega

/-- Words of one own signature at such a leaf. -/
def LW (t u : Fin 3 → ℕ) (p q : ℕ) : ℕ :=
  if (∀ j : Fin 3, t j ≤ cp j → j.val ≠ p) ∧ ∀ j : Fin 3, u j ≤ cp j → j.val ≠ q then Tc (eT t u p q 0) (eT t u p q 1) (eT t u p q 2) else 0

theorem leaf2 (t u : Fin 3 → ℕ) (l m x : Leaf) : ∑ w, ind (okS t l x w) * ind (okS u m x w) = LW t u (lv l x) (lv m x) := by
  unfold LW
  split_ifs with h
  · unfold Tc
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    have e : ∀ j : Fin 3, ((j.val < lv l x → dig w j < t j) ∧ (j.val < lv m x → dig w j < u j)) ↔ dig w j < eT t u (lv l x) (lv m x) j := fun j => by
      have := dig_le w j
      unfold eT
      split_ifs <;> simp_all <;> omega
    have e2 : (okS t l x w ∧ okS u m x w) ↔ dig w 0 < eT t u (lv l x) (lv m x) 0 ∧ dig w 1 < eT t u (lv l x) (lv m x) 1 ∧ dig w 2 < eT t u (lv l x) (lv m x) 2 := by
      rw [okS_lv, okS_lv, and_iff_right h.1, and_iff_right h.2, ← forall_and]
      simp only [e]
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp
    rw [← ind_and, ind_iff e2]
    by_cases h' : dig w 0 < eT t u (lv l x) (lv m x) 0 ∧ dig w 1 < eT t u (lv l x) (lv m x) 1 ∧ dig w 2 < eT t u (lv l x) (lv m x) 2
    · rw [ind_t h', if_pos h']
    · rw [ind_f h', if_neg h']
  · rw [Nat.cast_zero]
    refine sum_eq_zero fun w _ => ?_
    rw [← ind_and]
    refine ind_f fun h' => h ?_
    rw [okS_lv, okS_lv] at h'
    exact ⟨h'.1.1, h'.2.1⟩

/-- Weight of one own signature under the grid points `t` at `l` and `u` at `m`. -/
def UU (d : ℕ) (t u : Fin 3 → ℕ) (Y V : ℤ) : ℤ :=
  ((PT d).map fun k => (LW t u k.1 k.2 : ℤ) * ((if k.1 = 3 then Y else 1) * if k.2 = 3 then V else 1)).sum

theorem ownT (t u : Fin 3 → ℕ) {l m : Leaf} (h : l ≠ m) (Y V : ℤ) :
    ∑ p : Leaf × Wd, ind (okS t l p.1 p.2) * ind (okS u m p.1 p.2) * w2 l m Y V p.1 = UU (dvl l m) t u Y V := by
  rw [Fintype.sum_prod_type]
  simp_rw [← sum_mul, leaf2]
  unfold UU
  rw [← ((PT_ok l m h).map _).sum_eq, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  refine sum_congr rfl fun x _ => ?_
  unfold w2
  simp only [Function.comp, ← lv3]

/-! ### Other signatures -/

end
end PWS
end

/-! ### `S2795/PairTSCnt.lean` -/
section
/-!
# The counting lemma for two target leaves of one owner (`TCnt.lean`)
-/
namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC card_wd cks_spec cksq_spec count count2 countQ countT countW cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset

section
attribute [local instance 10] Classical.propDecidable

/-- Differences of the covered words. -/
def nG (t : ℕ × ℕ × ℕ) : ℤ := nu (fun a b c => (gT a b c : ℤ)) t.1 t.2.1 t.2.2

variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem tw_mob (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : (tw M l r v : ℤ) = ∑ t ∈ Gd, nG t * ((∏ i : M, ind (okS (vc t) l (r i) (v i))) *
    ind (∀ j ∈ fG t, ¬ ∀ x ∈ Dl l j, ∃ i : {i : Z // i ∉ M}, r i = x)) := by
  have c0 : tau M l r v 0 ≤ 9 := tau_cap M l r v 0
  have c1 : tau M l r v 1 ≤ 9 := tau_cap M l r v 1
  have c2 : tau M l r v 2 ≤ 7 := tau_cap M l r v 2
  have e : (tw M l r v : ℤ) = (fun a b c => (gT a b c : ℤ)) (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) :=
    congrArg Nat.cast (if_pos ⟨Nat.lt_succ_of_le c0, Nat.lt_succ_of_le c1, Nat.lt_succ_of_le c2⟩ : gT _ _ _ = tw M l r v).symm
  refine (e.trans (mob (fun a b c => (gT a b c : ℤ)) (n0 := 10) (n1 := 10) (n2 := 8) (fun b c => by simp [gT]) (fun a c => by simp [gT])
    (fun a b => by simp [gT]) (by omega) (by omega) (by omega))).trans ?_
  unfold Gd
  rw [sum_product]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_product]
  refine sum_congr rfl fun b hb => sum_congr rfl fun c hc => ?_
  rw [mem_range] at ha hb hc
  have ht : ∀ j, vc (a, b, c) j ≤ cp j + 1 := fun j => by fin_cases j <;> simp [vc, cp] <;> omega
  have h := tau_le M l r v (vc (a, b, c)) ht
  unfold nG
  congr 1
  rw [← ind_and, ← ind_and, ind_iff (show _ ↔ ∀ j, tau M l r v j ≤ vc (a, b, c) j by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp [vc, and_assoc]), ind_iff h, ind_and, ind_all]
  rfl

/-- All outcomes with `a` own and `b` other signatures, as a double sum over the grid. -/
def ZT (d a b : ℕ) (Y V : ℤ) : ℤ := ∑ t ∈ Gd, ∑ u ∈ Gd, nG t * nG u * (UU d (vc t) (vc u) Y V ^ a * FF d (fG t) (fG u) b Y V)

/-- **Counting lemma for two target leaves of one owner.** -/
theorem countT (M : Finset Z) {l m : Leaf} (h : l ≠ m) (Y V : ℤ) : ∑ r : Z → Leaf, ∑ v : M → Wd, (tw M l r v : ℤ) * tw M m r v *
    (Y ^ (univ.filter fun i => r i = l).card * V ^ (univ.filter fun i => r i = m).card) = ZT (dvl l m) M.card (Fintype.card Z - M.card) Y V := by
  simp_rw [← w2_prod, tw_mob, sum_mul_sum, sum_mul]
  have sw : ∀ F : (Z → Leaf) → (M → Wd) → (ℕ × ℕ × ℕ) → ℤ, ∑ r, ∑ v, ∑ a ∈ Gd, F r v a = ∑ a ∈ Gd, ∑ r, ∑ v, F r v a := fun F => by
    rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
  unfold ZT
  rw [sw]
  refine sum_congr rfl fun t _ => ?_
  rw [sw]
  refine sum_congr rfl fun u _ => ?_
  let O : (M → Leaf × Wd) → ℤ := fun p => ∏ i, (ind (okS (vc t) l (p i).1 (p i).2) * ind (okS (vc u) m (p i).1 (p i).2) * w2 l m Y V (p i).1)
  let Fo : ({i // i ∉ M} → Leaf) → ℤ := fun r => ind (∀ d ∈ fG t, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) * ind (∀ d ∈ fG u, ¬ ∀ x ∈ Dl m d, ∃ i, r i = x) * ∏ i, w2 l m Y V (r i)
  refine (sum_congr rfl fun r _ => sum_congr rfl fun v _ => show _ = nG t * nG u * (O (fun i => (r i, v i)) * Fo fun i => r i) by
    rw [prod_split M]
    simp only [O, Fo, prod_mul_distrib]
    ring).trans ?_
  simp_rw [← mul_sum, ← sum_mul]
  congr 1
  have e2 := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) fun _ : Z => Leaf)
    (fun r => (∑ v : M → Wd, O fun i => (r i, v i)) * Fo fun i => r i)
    (fun q => (∑ v : M → Wd, O fun i => (q.1 i, v i)) * Fo q.2) fun r => rfl
  rw [e2, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← sum_mul, foreignF h, Fintype.card_subtype_compl, Fintype.card_coe]
  congr 1
  have e3 := Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow M (fun _ => Leaf) fun _ => Wd) O
    (fun q => O fun i => (q.1 i, q.2 i)) fun p => rfl
  rw [Fintype.sum_prod_type] at e3
  rw [← e3]
  have e4 := sum_fn (F := M) fun p : Leaf × Wd => ind (okS (vc t) l p.1 p.2) * ind (okS (vc u) m p.1 p.2) * w2 l m Y V p.1
  rw [Fintype.card_coe, ownT _ _ h] at e4
  exact e4
end
end PWS
end

/-! ### `S2795/PairTSSnd.lean` -/
section
/-!
# The kernel program computes the two-leaf sum of one owner (`TSnd.lean`)
-/
namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC card_wd cks_spec cksq_spec count count2 countQ countT countW cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Finset
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf lv mean_far mean_n mean_prod mean_sib mean_sq mean_two meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT start_ok sum_if t1 t2 t3 tN tNQ tN_U tabC u0 u0_le u1 u1_le u2 u2_le u_sib w14
open PWL
open P512T hiding aq aw cw gl gp ot sp trm tsA ug ugk
open PWT
open PD0 hiding cnt
open PDW
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab get_tab get_eq fo_eq sumR)

noncomputable def gr (t : ℕ × ℕ × ℕ) : List ℕ := gp t.1 t.2.1 t.2.2

theorem gl_sum (i S : ℕ) (f : List ℕ → ℕ) (hf : ∀ e, get 0 e i = 0 → f e = 0) :
    ((ad f (gl i S) : ℕ) : ℤ) = ∑ t ∈ Gd, if gq t = S then (f (gr t) : ℤ) else 0 := by
  have key : ∀ l : List ℕ, ((fo (fun k r => fn1 (gp (Nat.div k 80) (Nat.mod (Nat.div k 8) 10) (Nat.mod k 8)) fun e =>
      cond (Nat.beq (get 0 e 0) S) (cond (Nat.beq (get 0 e i) 0) r (e :: r)) r) [] l).map f).sum =
        (l.map fun k => if gq (k / 80, k / 8 % 10, k % 8) = S then f (gr (k / 80, k / 8 % 10, k % 8)) else 0).sum := fun l => by
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      refine (congrArg (fun r => (List.map f r).sum) ((fn1_eq _ _).trans ((cond_beq _ _ _ _).trans (if_congr Iff.rfl (cond_beq _ _ _ _) rfl)))).trans ?_
      have e0 : get 0 (gp (Nat.div k 80) (Nat.mod (Nat.div k 8) 10) (Nat.mod k 8)) 0 = gq (k / 80, k / 8 % 10, k % 8) := rfl
      rw [e0]
      split_ifs with h1 h2
      · rw [show f (gr (k / 80, k / 8 % 10, k % 8)) = 0 from hf _ h2, zero_add]; rfl
      · rw [List.map_cons, List.sum_cons]; rfl
      · rw [zero_add]; rfl
  rw [ad_eq]
  unfold gl Gd
  rw [key, sumR, Nat.cast_sum, sum_product]
  simp only [sum_product]
  rw [← sum800 fun a b c => if gq (a, b, c) = S then (f (gr (a, b, c)) : ℤ) else 0]
  exact sum_congr rfl fun k _ => by split_ifs <;> simp

/-- Two lists. -/
theorem sp_eq (d Y V a : ℕ) {i j : ℕ} (S T : ℕ) : ((sp d Y V a i j (gl i S) (gl j T) : ℕ) : ℤ) = ∑ t ∈ Gd, ∑ u ∈ Gd, if gq t = S ∧ gq u = T then
    ((get 0 (gr t) i : ℕ) : ℤ) * ((get 0 (gr u) j : ℕ) : ℤ) * (ug d Y V (gr t) (gr u) (mi (ka d (gr t)) (ka d (gr u))) (mi (kb d (gr t)) (kb d (gr u))) : ℤ) ^ a else 0 := by
  have tr : ∀ e f, PWT.trm d Y V a i j e f = get 0 e i * get 0 f j * ug d Y V e f (mi (ka d e) (ka d f)) (mi (kb d e) (kb d f)) ^ a := fun e f => rfl
  unfold sp
  rw [gl_sum i S _ fun e he => by rw [ad_eq, List.map_congr_left fun f _ => (tr e f).trans (by rw [he, zero_mul, zero_mul])]; simp]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rw [gl_sum j T _ fun f hf => by rw [tr, hf]; simp]
    refine sum_congr rfl fun u _ => ?_
    simp only [h, true_and, tr]
    split_ifs <;> push_cast <;> rfl
  · exact (sum_eq_zero fun u _ => if_neg fun h' => h h'.1).symm

/-! ### Weight of one own signature -/

theorem LW_ex (a b c x y z p q : ℕ) : LW ![a, b, c] ![x, y, z] p q =
    if ((a ≤ 8 → 0 ≠ p) ∧ (b ≤ 8 → 1 ≠ p) ∧ (c ≤ 6 → 2 ≠ p)) ∧ (x ≤ 8 → 0 ≠ q) ∧ (y ≤ 8 → 1 ≠ q) ∧ (z ≤ 6 → 2 ≠ q) then
      Tc (min (if 0 < p then a else 9) (if 0 < q then x else 9)) (min (if 1 < p then b else 9) (if 1 < q then y else 9)) (min (if 2 < p then c else 7) (if 2 < q then z else 7)) else 0 := by
  unfold LW
  refine if_congr (and_congr ?_ ?_) rfl rfl <;> rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ] <;> simp [cp]
set_option maxHeartbeats 2000000 in
theorem ug_eq (Y V : ℕ) {d : ℕ} (hd : d < 3) {t u : ℕ × ℕ × ℕ} (ht : t ∈ Gd) (hu : u ∈ Gd) :
    (ug d Y V (gr t) (gr u) (mi (ka d (gr t)) (ka d (gr u))) (mi (kb d (gr t)) (kb d (gr u))) : ℤ) = UU d (vc t) (vc u) Y V := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨x, y, z⟩ := u
  simp only [Gd, mem_product, mem_range] at ht hu
  obtain ⟨ha, hb, hc⟩ := ht
  obtain ⟨hx, hy, hz⟩ := hu
  have t52 : Tc 9 9 7 = 255 := by decide +kernel
  have g : ∀ p q r, p < 10 → q < 10 → r < 8 → g3 TT p q r = Tc p q r := fun p q r h1 h2 h3 => TT_eq h1 h2 h3
  have ma : min a x < 10 := by omega
  have mb : min b y < 10 := by omega
  have s3 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rw [mi_eq, mi_eq]
  have q0 : min a 9 = a := by omega
  have q1 : min b 9 = b := by omega
  have q2 : min c 7 = c := by omega
  have q3 : min 9 x = x := by omega
  have q4 : min 9 y = y := by omega
  have q5 : min 7 z = z := by omega
  have E : ∀ m n, ug d Y V (gr (a, b, c)) (gr (x, y, z)) m n = cw d m n + (get 0 [cond (Nat.ble x 8) 0 1, cond (Nat.ble y 8) 0 1, cond (Nat.ble z 6) 0 1] d * aw d Y a b c m n +
      get 0 [cond (Nat.ble a 8) 0 1, cond (Nat.ble b 8) 0 1, cond (Nat.ble c 6) 0 1] d * aw d V x y z m n) := fun m n => by
    rcases s3 with rfl | rfl | rfl <;> rfl
  rw [E]
  rcases s3 with rfl | rfl | rfl
  · change ((0 + (cond (Nat.ble x 8) 0 1 * (g3 TT a b c * Y + (cond (Nat.ble c 6) 0 (g3 TT a b 7) + cond (Nat.ble b 8) 0 (2 * g3 TT a 9 7))) +
      cond (Nat.ble a 8) 0 1 * (g3 TT x y z * V + (cond (Nat.ble z 6) 0 (g3 TT x y 7) + cond (Nat.ble y 8) 0 (2 * g3 TT x 9 7)))) : ℕ) : ℤ) = _
    simp only [cond_ble]
    simp only [UU, vc, PT, LW_ex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [q0, q1, q2, q3, q4, q5]
    rw [g a b c ha hb hc, g a b 7 ha hb (by omega), g a 9 7 ha (by omega) (by omega), g x y z hx hy hz, g x y 7 hx hy (by omega), g x 9 7 hx (by omega) (by omega)]
    by_cases h1 : a ≤ 8 <;> by_cases h2 : b ≤ 8 <;> by_cases h3 : c ≤ 6 <;> by_cases h4 : x ≤ 8 <;> by_cases h5 : y ≤ 8 <;> by_cases h6 : z ≤ 6 <;>
      simp only [← not_le, min_le_iff, h1, h2, h3, h4, h5, h6, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, or_self, and_self, if_true, if_false] <;> push_cast <;> ring
  · change (((cond (Nat.ble (min (1 * a) (1 * x)) 8) 0 1020) + (cond (Nat.ble y 8) 0 1 * (g3 TT (min (1 * a) (1 * x)) b c * Y + cond (Nat.ble c 6) 0 (g3 TT (min (1 * a) (1 * x)) b 7)) +
      cond (Nat.ble b 8) 0 1 * (g3 TT (min (1 * a) (1 * x)) y z * V + cond (Nat.ble z 6) 0 (g3 TT (min (1 * a) (1 * x)) y 7))) : ℕ) : ℤ) = _
    simp only [cond_ble, one_mul]
    simp only [UU, vc, PT, LW_ex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [q1, q2, q4, q5, t52]
    rw [g _ b c ma hb hc, g _ b 7 ma hb (by omega), g _ y z ma hy hz, g _ y 7 ma hy (by omega)]
    by_cases h1 : a ≤ 8 <;> by_cases h2 : b ≤ 8 <;> by_cases h3 : c ≤ 6 <;> by_cases h4 : x ≤ 8 <;> by_cases h5 : y ≤ 8 <;> by_cases h6 : z ≤ 6 <;>
      simp only [← not_le, min_le_iff, h1, h2, h3, h4, h5, h6, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, or_self, and_self, if_true, if_false] <;> push_cast <;> ring
  · change (((cond (Nat.ble (min (1 * a) (1 * x)) 8) 0 1020) + (cond (Nat.ble (min (1 * b) (1 * y)) 8) 0 (2 * g3 TT (min (1 * a) (1 * x)) 9 7)) +
      (cond (Nat.ble z 6) 0 1 * (g3 TT (min (1 * a) (1 * x)) (min (1 * b) (1 * y)) c * Y) + cond (Nat.ble c 6) 0 1 * (g3 TT (min (1 * a) (1 * x)) (min (1 * b) (1 * y)) z * V)) : ℕ) : ℤ) = _
    simp only [cond_ble, one_mul]
    simp only [UU, vc, PT, LW_ex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [q2, q5, t52]
    rw [g _ _ c ma mb hc, g _ _ z ma mb hz, g _ 9 7 ma (by omega) (by omega)]
    by_cases h1 : a ≤ 8 <;> by_cases h2 : b ≤ 8 <;> by_cases h3 : c ≤ 6 <;> by_cases h4 : x ≤ 8 <;> by_cases h5 : y ≤ 8 <;> by_cases h6 : z ≤ 6 <;>
      simp only [← not_le, min_le_iff, h1, h2, h3, h4, h5, h6, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, or_self, and_self, if_true, if_false] <;> push_cast <;> ring

end PWS
end

/-! ### `S2795/PairTSVal.lean` -/
section
/-! The program of one owner load computes `4 ZT 0 + 2 ZT 1 + ZT 2` (`TVal.lean`). -/
namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC card_wd cks_spec cksq_spec count count2 countQ countT countW cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Finset
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf lv mean_far mean_n mean_prod mean_sib mean_sq mean_two meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT start_ok sum_if t1 t2 t3 tN tNQ tN_U tabC u0 u0_le u1 u1_le u2 u2_le u_sib w14
open PWL
open P512T hiding aq aw cw gl gp ot sp trm tsA ug ugk
open PWT
open PD0 hiding cnt
open PDW
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab get_tab get_eq fo_eq sumR)

theorem nG_eq (t : ℕ × ℕ × ℕ) : nG t = ((get 0 (gr t) 1 : ℕ) : ℤ) - ((get 0 (gr t) 2 : ℕ) : ℤ) := by
  obtain ⟨x, y, z⟩ := t
  change _ = ((Nat.sub (dP TT x y z) (dN TT x y z) : ℕ) : ℤ) - ((Nat.sub (dN TT x y z) (dP TT x y z) : ℕ) : ℤ)
  have e1 : nG (x, y, z) = (dP TT x y z : ℤ) - dN TT x y z := by
    unfold dP dN nG nu
    simp only [gT_eq, Nat.add_eq, Nat.succ_eq_add_one]
    push_cast; ring
  rw [e1, Nat.sub_eq, Nat.sub_eq]; omega

/-- Own signatures for the open levels `S`, `T`. -/
noncomputable def OO (d a S T : ℕ) (Y V : ℤ) : ℤ := ∑ t ∈ Gd, ∑ u ∈ Gd, if gq t = S ∧ gq u = T then nG t * nG u * UU d (vc t) (vc u) Y V ^ a else 0

noncomputable def PL (i : ℕ) : List (List (List ℕ)) := tab 8 fun S => gl i S

theorem ot_eq (Y V a : ℕ) {d k : ℕ} (hd : d < 3) (hk : k < 64) :
    ((get 0 (get [] (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2)) d) k : ℕ) : ℤ) - ((get 0 (get [] (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1)) d) k : ℕ) : ℤ) =
      OO d a (k / 8) (k % 8) Y V := by
  have h1 : k / 8 < 8 := by omega
  have h2 : k % 8 < 8 := by omega
  have g : ∀ i S, S < 8 → get [] (PL i) S = gl i S := fun i S h => get_tab _ _ h
  have e : ∀ i j P' N', get 0 (get [] (ot Y V a i j (PL 1) (PL 2) P' N') d) k =
      PWT.sp d Y V a 1 i (get [] (PL 1) (k / 8)) (get [] P' (k % 8)) + PWT.sp d Y V a 2 j (get [] (PL 2) (k / 8)) (get [] N' (k % 8)) := fun i j P' N' => by
    unfold ot
    rw [get_tab _ _ hd, get_tab _ _ hk]; rfl
  rw [e, e, g 1 _ h1, g 2 _ h1, g 1 _ h2, g 2 _ h2, Nat.cast_add, Nat.cast_add, sp_eq, sp_eq, sp_eq, sp_eq]
  unfold OO
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => sum_congr rfl fun u hu => ?_
  rw [ug_eq Y V hd ht hu, nG_eq, nG_eq]
  split_ifs
  · ring
  · ring

theorem OO_sum (d a b : ℕ) (Y V : ℤ) : ∑ k ∈ range 64, OO d a (k / 8) (k % 8) Y V * FF d (Sb (k / 8)) (Sb (k % 8)) b Y V = ZT d a b Y V := by
  unfold OO ZT
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  obtain ⟨t1, t2⟩ := fc_eq t.1 t.2.1 t.2.2
  obtain ⟨u1, u2⟩ := fc_eq u.1 u.2.1 u.2.2
  have e1 : gq t < 8 := t1
  have e2 : gq u < 8 := u1
  have e3 : Sb (gq t) = fG t := t2
  have e4 : Sb (gq u) = fG u := u2
  rw [sum_eq_single (8 * gq t + gq u)]
  · rw [show (8 * gq t + gq u) / 8 = gq t by omega, show (8 * gq t + gq u) % 8 = gq u by omega, if_pos ⟨rfl, rfl⟩, e3, e4]; ring
  · intro k _ hk
    rw [if_neg fun h => hk (by omega), zero_mul]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

/-- The packed outcomes for owner load `a`. -/
noncomputable def zTs (Y V a b : ℕ) : ℕ :=
  Nat.sub (zb Y V b (ob CFP CFN (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2)) (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1))))
    (zb Y V b (ob CFP CFN (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1)) (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2))))

theorem zTs_eq (Y V a b : ℕ) {N : ℕ} (hN : (N : ℤ) = 4 * ZT 0 a b Y V + 2 * ZT 1 a b Y V + ZT 2 a b Y V) : zTs Y V a b = N := by
  have z : ∀ A B : List ℕ, ((zb Y V b A : ℕ) : ℤ) - (zb Y V b B : ℕ) = ∑ h ∈ range 28, (((get 0 A h : ℕ) : ℤ) - ((get 0 B h : ℕ) : ℤ)) * bF b Y V (h / 7) (h % 7) := fun A B => by
    unfold zb
    rw [adR, adR, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun h hh => ?_
    rw [← bs4_eq Y V b (mem_range.mp hh), Nat.mul_eq, Nat.mul_eq, Nat.pow_eq]; push_cast; ring
  have key : ((zb Y V b (ob CFP CFN (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2)) (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1))) : ℕ) : ℤ) -
      (zb Y V b (ob CFP CFN (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1)) (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2))) : ℕ) = N := by
    rw [z, sum_congr rfl fun h hh => by rw [ob_eq _ _ (mem_range.mp hh), sum_mul], sum_comm, hN]
    have one : ∀ d < 3, ∑ h ∈ range 28, ((get 0 [4, 2, 1] d : ℕ) : ℤ) * (∑ k ∈ range 64, cfN d k h *
        (((get 0 (get [] (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2)) d) k : ℕ) : ℤ) - ((get 0 (get [] (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1)) d) k : ℕ) : ℤ))) *
          bF b Y V (h / 7) (h % 7) = ((get 0 [4, 2, 1] d : ℕ) : ℤ) * ZT d a b Y V := fun d hd => by
      rw [← OO_sum, mul_sum]
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [ot_eq Y V a hd hk]
      unfold FF
      rw [← sum28 fun i j => cF d (Sb (k / 8)) (Sb (k % 8)) i j * bF b Y V i j, mul_sum, mul_sum]
      refine sum_congr rfl fun h hh => ?_
      rw [cF_chk d hd k hk h (mem_range.mp hh)]
      unfold cfN; ring
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, one 0 (by omega), one 1 (by omega), one 2 (by omega)]
    simp [get_eq]
  unfold zTs
  rw [Nat.sub_eq]
  omega
end PWS
end

/-! ### `S2795/PairTSOk.lean` -/
section
/-!
# The kernel check proves the law of two leaves of one owner (`TOk.lean`)
-/
namespace PWS
open P512S hiding APg Bd DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC card_wd cks_spec cksq_spec count count2 countQ countT countW cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Finset
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf lv mean_far mean_n mean_prod mean_sib mean_sq mean_two meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT start_ok sum_if t1 t2 t3 tN tNQ tN_U tabC u0 u0_le u1 u1_le u2 u2_le u_sib w14
open PWL
open P512T hiding aq aw cw gl gp ot sp trm tsA ug ugk
open PWT
open PD0 hiding cnt
open PDW
open ShrincsGolfCandidate.M167_2832.SplitPack (pack)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_const)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)

/-! ### What the check says -/

theorem tsA_spec {W q a : ℕ} {K : List (List (List ℕ))} (h : tsA W q a K = true) {s x j : ℕ} (hsT : s ≤ q) (ha : a ≤ s) (hx : x + (x + j) ≤ s) (hax : a + x ≠ 0) :
    (slot W (zTs ((2 ^ W) ^ 32) (2 ^ W) a (s - a)) (32 * x + (x + j)) + if j = 0 then 0 else slot W (zTs ((2 ^ W) ^ 32) (2 ^ W) a (s - a)) (32 * (x + j) + x)) * 2 ^ 40 ≤
      255 ^ (a + 2) * 8 ^ s * tss K s x j (min s 8 - a) := by
  unfold tsA at h
  rw [fn_eq, fn_eq, fn3_eq, fn3_eq, fn2_eq, fn2_eq, fn1_eq, fn1_eq] at h
  have h1 := al_iff h s (Nat.lt_succ_of_le hsT)
  rw [cond_ble, if_pos ha, fn_eq, fn_eq, cond_ble] at h1
  have h2 := ckt_spec h1 hx hax
  rw [← Nat.min_def] at h2
  exact h2

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Packed outcomes for the leaves `l`, `m`. -/
noncomputable def pk (W : ℕ) (M : Finset Z) (l m : Leaf) : ℕ := ∑ p : (Z → Leaf) × (M → Wd), tw M l p.1 p.2 * tw M m p.1 p.2 * (((2 ^ W) ^ 32) ^ hi p.1 l * (2 ^ W) ^ hi p.1 m)

theorem pk_eq (W : ℕ) (M : Finset Z) {l m : Leaf} (h : l ≠ m) : (pk W M l m : ℤ) = ZT (dvl l m) M.card (Fintype.card Z - M.card) ((2 ^ W) ^ 32 : ℕ) (2 ^ W : ℕ) := by
  rw [← countT M h]
  unfold pk
  rw [Fintype.sum_prod_type]
  push_cast; rfl

theorem tw_sum {q W : ℕ} (hW : 7 * (8 ^ q * 255 ^ 9) < 2 ^ W) (M : Finset Z) (hZ : Fintype.card Z ≤ q) (ha : M.card < 8) (l : Leaf) (m : Fin 7 → Leaf) :
    ∑ o : Fin 7 × (Z → Leaf) × (M → Wd), tw M l o.2.1 o.2.2 * tw M (m o.1) o.2.1 o.2.2 < 2 ^ W := by
  refine lt_of_le_of_lt ((sum_le_sum fun o _ => (Nat.mul_le_mul (Tc_le _ _ _) (Tc_le _ _ _) : _ ≤ 255 * 255)).trans ?_) hW
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fun, card_wd, Fintype.card_coe, Fintype.card_fin, smul_eq_mul]
  have e : 255 ^ M.card * (255 * 255) ≤ 255 ^ 9 := by
    rw [show 255 ^ M.card * (255 * 255) = 255 ^ (M.card + 2) by ring]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 7 * (8 ^ Fintype.card Z * 255 ^ M.card) * (255 * 255) = 7 * (8 ^ Fintype.card Z * (255 ^ M.card * (255 * 255))) := by ring
    _ ≤ 7 * (8 ^ q * 255 ^ 9) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hZ) e)

/-- One slot. -/
theorem pk_slot {q W : ℕ} (hq : q < 32) (hW : 7 * (8 ^ q * 255 ^ 9) < 2 ^ W) (M : Finset Z) (hZ : Fintype.card Z ≤ q) (ha : M.card < 8) {l m : Leaf} (h : l ≠ m) {x y : ℕ}
    (hxy : x + y ≤ Fintype.card Z) : slot W (pk W M l m) (32 * x + y) = ∑ p : (Z → Leaf) × (M → Wd), if hi p.1 l = x ∧ hi p.1 m = y then tw M l p.1 p.2 * tw M m p.1 p.2 else 0 := by
  refine slot2 (fun p : (Z → Leaf) × (M → Wd) => tw M l p.1 p.2 * tw M m p.1 p.2) (fun p => hi p.1 l) (fun p => hi p.1 m) (lt_of_le_of_lt hZ hq) (fun p => hits_le p.1 h) ?_ hxy
  have := tw_sum hW M hZ ha l fun _ => m
  simp only [Fintype.sum_prod_type (α₁ := Fin 7), Fin.sum_const, smul_eq_mul] at this
  omega

/-- The packed outcomes as a function of the distance. -/
noncomputable def zd (W d a b : ℕ) : ℕ := (ZT d a b ((2 ^ W) ^ 32 : ℕ) (2 ^ W : ℕ)).toNat
theorem zd_eq (W : ℕ) (M : Finset Z) {l m : Leaf} (h : l ≠ m) : zd W (dvl l m) M.card (Fintype.card Z - M.card) = pk W M l m := by
  unfold zd; rw [← pk_eq W M h, Int.toNat_natCast]

theorem sl7 {q W : ℕ} (hq : q < 32) (hW : 7 * (8 ^ q * 255 ^ 9) < 2 ^ W) {a b : ℕ} (hab : a + b ≤ q) (ha : a < 8) {x y : ℕ} (hxy : x + y ≤ a + b) :
    slot W (zTs ((2 ^ W) ^ 32) (2 ^ W) a b) (32 * x + y) = 4 * slot W (zd W 0 a b) (32 * x + y) + 2 * slot W (zd W 1 a b) (32 * x + y) + slot W (zd W 2 a b) (32 * x + y) := by
  obtain ⟨M, -, hM⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (a + b)))) (n := a) (by rw [card_univ, Fintype.card_fin]; omega)
  have hsT : Fintype.card (Fin (a + b)) = a + b := Fintype.card_fin _
  have h0 : ∀ k : Fin 7, (0 : Leaf) ≠ k.succ := fun k => (Fin.succ_ne_zero k).symm
  have e : ∀ k : Fin 7, zd W (dvl 0 k.succ) a b = pk W M 0 k.succ := fun k => by
    have := zd_eq W M (h0 k)
    rwa [hM, hsT, Nat.add_sub_cancel_left] at this
  have e1 : zTs ((2 ^ W) ^ 32) (2 ^ W) a b = ∑ k : Fin 7, pk W M 0 k.succ := by
    refine zTs_eq _ _ _ _ ?_
    have nn : ∀ k : Fin 7, ((zd W (dvl 0 k.succ) a b : ℕ) : ℤ) = ZT (dvl 0 k.succ) a b ((2 ^ W) ^ 32 : ℕ) (2 ^ W : ℕ) := fun k => by
      rw [e k, pk_eq W M (h0 k), hM, hsT, Nat.add_sub_cancel_left]
    have n0 := nn 3
    have n1 := nn 1
    have n2 := nn 0
    rw [show dvl 0 (Fin.succ 3) = 0 by decide +kernel] at n0
    rw [show dvl 0 (Fin.succ 1) = 1 by decide +kernel] at n1
    rw [show dvl 0 (Fin.succ 0) = 2 by decide +kernel] at n2
    rw [← sum_congr rfl fun k _ => e k, sev fun d => zd W d a b, ← n0, ← n1, ← n2]
    push_cast; ring
  rw [← sev fun d => slot W (zd W d a b) (32 * x + y), e1]
  have e2 : ∑ k : Fin 7, pk W M 0 k.succ = ∑ o : Fin 7 × (Fin (a + b) → Leaf) × (M → Wd), tw M 0 o.2.1 o.2.2 * tw M o.1.succ o.2.1 o.2.2 *
      (((2 ^ W) ^ 32) ^ hi o.2.1 0 * (2 ^ W) ^ hi o.2.1 o.1.succ) := by rw [Fintype.sum_prod_type]; rfl
  rw [e2, slot2 (fun o : Fin 7 × (Fin (a + b) → Leaf) × (M → Wd) => tw M 0 o.2.1 o.2.2 * tw M o.1.succ o.2.1 o.2.2) (fun o => hi o.2.1 0) (fun o => hi o.2.1 o.1.succ)
    (lt_of_le_of_lt hab hq) (fun o => hi_le o.2.1 (h0 o.1) hsT) (tw_sum hW M (by omega) (by omega) 0 fun k => k.succ) hxy, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [e k, pk_slot hq hW M (by omega) (by omega) (h0 k) (by omega)]

theorem full_lt {q W s : ℕ} (hW : 7 * (8 ^ q * 255 ^ 9) < 2 ^ W) (hsT : Fintype.card Z = s) (hZ : s ≤ q) : ∑ _o : Fin 7 × (Z → Leaf), 1 < 2 ^ W := by
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, hsT, smul_eq_mul, mul_one]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hW
  exact (Nat.pow_le_pow_right (by norm_num) hZ).trans (Nat.le_mul_of_pos_right _ (by positivity))

/-- The law: exact up to owner load 7, then everything counts as covered. -/
noncomputable def tsQ (W d a b x z : ℕ) : ℚ := if a < 8 then (if a + x = 0 ∨ a + z = 0 then 0 else (slot W (zd W d a b) (32 * x + z) : ℚ) / (255 ^ (a + 2) * 8 ^ (a + b))) else
  (slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ (a + b)) (32 * x + z) : ℚ) / 8 ^ (a + b)

theorem cov0T (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (h : M.card + hi r l = 0) : frZ M l r v = 0 := by
  refine frZ_zero M l r v ?_
  rintro (h' | ⟨i, hi'⟩)
  · have := card_pos.mpr h'; omega
  · have : 0 < hi r l := card_pos.mpr ⟨i, by simpa using hi'⟩
    omega

/-- **The exact law bounds every pair of leaves.** -/
theorem tsQ_ok {q W : ℕ} (hq : q < 32) (hW : 7 * (8 ^ q * 255 ^ 9) < 2 ^ W) : TSOK q (tsQ W) := by
  intro Z _ _ M l m x z hlm hZ hxz
  obtain ⟨s, hsT⟩ : ∃ s, Fintype.card Z = s := ⟨_, rfl⟩
  have hMs : M.card ≤ s := hsT ▸ card_le_univ M
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hsT]
  have cW : Fintype.card (M → Wd) = 255 ^ M.card := by rw [Fintype.card_fun, card_wd, Fintype.card_coe]
  change (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if hi r l = x ∧ hi r m = z then frZ M l r v * frZ M m r v else 0) ≤ _
  unfold tsQ
  rw [Nat.add_sub_cancel' (hsT ▸ hMs)]
  split_ifs with ha h0
  · refine le_of_eq ?_
    unfold umean
    rw [sum_eq_zero fun r _ => ?_, zero_div]
    rw [sum_eq_zero fun v _ => ?_, zero_div]
    split_ifs with h
    · rcases h0 with h0 | h0
      · rw [cov0T M l r v (by omega), zero_mul]
      · rw [cov0T M m r v (by omega), mul_zero]
    · rfl
  · rw [zd_eq W M hlm, pk_slot hq hW M hZ ha hlm hxz, Fintype.sum_prod_type, le_div_iff₀ (by positivity), hsT]
    unfold umean
    rw [cL, cW, ← sum_div]
    push_cast
    rw [div_div, pow_add, show ((255 : ℚ) ^ M.card * 255 ^ 2 * 8 ^ s) = (255 ^ M.card * 8 ^ s) * 255 ^ 2 by ring, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity), sum_mul]
    refine sum_le_sum fun r _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun v _ => ?_
    split_ifs
    · have h1 := frZ_le_tw M l r v
      have h2 := frZ_le_tw M m r v
      have := mul_le_mul h1 h2 (frZ_nonneg _ _ _ _) (by positivity)
      calc frZ M l r v * frZ M m r v * 255 ^ 2 ≤ (tw M l r v : ℚ) / 255 * ((tw M m r v : ℚ) / 255) * 255 ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    · rw [zero_mul]
  · have b1 : ∑ _r : Z → Leaf, 1 < 2 ^ W := by
      have := full_lt (Z := Z) hW hsT (hsT ▸ hZ)
      rw [Fintype.sum_prod_type, Fin.sum_const, smul_eq_mul] at this
      omega
    rw [hsT, full hsT hlm, slot2 (fun _ : Z → Leaf => 1) (fun r => hi r l) (fun r => hi r m) (lt_of_le_of_lt (hsT ▸ hZ) hq) (fun r => hi_le r hlm hsT) b1 (hsT ▸ hxz),
      umean, cL]
    push_cast
    refine div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) (by positivity)
    split_ifs
    · exact (umean_mono fun v => mul_le_one₀ (frZ_le_one M l r v) (frZ_nonneg M m r v) (frZ_le_one M m r v)).trans_eq (umean_const _ 1)
    · exact (umean_const _ 0).le

/-- **The law of two leaves of one owner holds for the literal `K`** if the nine closed checks pass. -/
theorem ts_ok {q W : ℕ} (hq : q < 32) (hW : 7 * (8 ^ q * 255 ^ 9) < 2 ^ W) {K : List (List (List ℕ))} (hA : ∀ a < 8, tsA W q a K = true) (hH : tsH W q K = true) : TSlit q K := by
  refine ⟨tsQ W, tsQ_ok hq hW, fun a b x z hab hxz hsT => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hxz
  rw [Nat.add_sub_cancel_left, le_div_iff₀ (by positivity)]
  have hj : (x < x + j) ↔ ¬ j = 0 := by omega
  simp only [hj]
  by_cases ha : a < 8
  · rw [min_eq_left ha.le]
    by_cases hax : a + x = 0
    · refine le_trans (le_of_eq ?_) (Nat.cast_nonneg _)
      have e1 : ∀ d, tsQ W d a b x (x + j) = 0 := fun d => by unfold tsQ; rw [if_pos ha, if_pos (Or.inl hax)]
      have e2 : ∀ d, tsQ W d a b (x + j) x = 0 := fun d => by unfold tsQ; rw [if_pos ha, if_pos (Or.inr hax)]
      unfold ks7
      simp [e1, e2]
    have spec := tsA_spec (hA a ha) hab (Nat.le_add_right a b) hsT hax
    rw [Nat.add_sub_cancel_left, sl7 hq hW hab ha hsT, sl7 hq hW hab ha (show x + j + x ≤ a + b by omega)] at spec
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    have e1 : ∀ d, tsQ W d a b x (x + j) = (slot W (zd W d a b) (32 * x + (x + j)) : ℚ) / (255 ^ (a + 2) * 8 ^ (a + b)) := fun d => by
      unfold tsQ; rw [if_pos ha, if_neg (by omega)]
    have e2 : ∀ d, tsQ W d a b (x + j) x = (slot W (zd W d a b) (32 * (x + j) + x) : ℚ) / (255 ^ (a + 2) * 8 ^ (a + b)) := fun d => by
      unfold tsQ; rw [if_pos ha, if_neg (by omega)]
    unfold ks7
    simp only [e1, e2]
    have D0 : (0 : ℚ) < 255 ^ (a + 2) * 8 ^ (a + b) := by positivity
    push_cast at spec'
    generalize (255 : ℚ) ^ (a + 2) * 8 ^ (a + b) = D at *
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) spec') D0
    split_ifs <;> field_simp <;> ring
  · have h8 : 8 ≤ a := by omega
    have s8 : 8 ≤ a + b := by omega
    rw [min_eq_right h8, min_eq_right s8, Nat.sub_self]
    have spec := tsH_spec hH hab s8 hsT
    have hc : Fintype.card (Fin (a + b)) = a + b := Fintype.card_fin _
    have h01 : (0 : Leaf) ≠ 1 := by decide
    have s7 : ∀ x y, x + y ≤ a + b → slot W (7 * ((2 ^ W) ^ 32 + 2 ^ W + 6) ^ (a + b)) (32 * x + y) = 7 * slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ (a + b)) (32 * x + y) := fun x y hxy => by
      have b7 := full_lt (Z := Fin (a + b)) hW hc hab
      have b1 : ∑ _r : Fin (a + b) → Leaf, 1 < 2 ^ W := by
        have := b7
        rw [Fintype.sum_prod_type, Fin.sum_const, smul_eq_mul] at this
        omega
      rw [full hc h01, slot2 (fun _ : Fin (a + b) → Leaf => 1) (fun r => hi r 0) (fun r => hi r 1) (lt_of_le_of_lt hab hq) (fun r => hi_le r h01 hc) b1 hxy]
      have e : 7 * ∑ r : Fin (a + b) → Leaf, 1 * (((2 ^ W) ^ 32) ^ hi r 0 * (2 ^ W) ^ hi r 1) = ∑ o : Fin 7 × (Fin (a + b) → Leaf), 1 * (((2 ^ W) ^ 32) ^ hi o.2 0 * (2 ^ W) ^ hi o.2 1) := by
        simp only [Fintype.sum_prod_type (α₁ := Fin 7), Fin.sum_const, smul_eq_mul]
      rw [e, slot2 (fun _ : Fin 7 × (Fin (a + b) → Leaf) => 1) (fun o => hi o.2 0) (fun o => hi o.2 1) (lt_of_le_of_lt hab hq) (fun o => hi_le o.2 h01 hc) b7 hxy, Fintype.sum_prod_type]
      exact (Fin.sum_const 7 _).trans (smul_eq_mul _ _)
    rw [s7 _ _ hsT, s7 _ _ (show x + j + x ≤ a + b by omega)] at spec
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    have e1 : ∀ d x z, tsQ W d a b x z = (slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ (a + b)) (32 * x + z) : ℚ) / 8 ^ (a + b) := fun d x z => by
      unfold tsQ; rw [if_neg ha]
    unfold ks7
    simp only [e1]
    have D0 : (0 : ℚ) < 8 ^ (a + b) := by positivity
    generalize ((2 ^ W) ^ 32 + 2 ^ W + 6) ^ (a + b) = X at *
    push_cast at spec'
    generalize (8 : ℚ) ^ (a + b) = D at *
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) spec') D0
    split_ifs <;> field_simp <;> ring
end
end PWS
end
