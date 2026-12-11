import ShrincsGolfCandidate.Match.CodeWSplitLo
import ShrincsGolfCandidate.Match.CodeWTR
/-!
# Light-diagonal pair split (`B2-AMGM`) bridge to `SplitLe` (`CodeWSplitThy.lean`)

Zero edits to `CodeWBase`, `CodeWTP`, `CodeWTQ`, `CodeWTR`, `CodeWS2`, `CodeWP*`, `CodeWQ*`.
Combines `CodeWSplitLo` (`S2 < K` AM-GM bound), `CodeWPathFrac` (fractional `PathLeFrac`),
and `CodeWTR` (`S2 ≥ K` pair certificate on `{ S2 q with V := VL }`) into `SplitLe U q a b c`.
-/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000

/-! ### Part 3: Light-diagonal `phiL`, `pairSumL`, and AM-GM counting (`PWS`) -/

section
namespace PWS
set_option linter.unusedSectionVars false
attribute [local instance 10] Classical.propDecidable
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq

/-- A middle-round path `PtM k` as a `Pth k`. -/
def toP : (k : ℕ) → PtM k → P512S.Pth k
  | 0, _ => ()
  | k + 1, s => (s.1, toP k s.2)

/-- Middle-round score evaluated on a `TpM` tape. -/
noncomputable def scM {I Λ : Type} [Fintype I] [DecidableEq I] :
    (k : ℕ) → (I → Owner) → Owner → PtM k → TpM I Λ k → ℕ
  | 0, p, t, _, _ => P512E.ls (clA p t).card
  | k + 1, p, t, l, h =>
    sc8 scQ (clA p t).card (frc p t l.1 h.1 h.2.1) +
      scM k (fun i => shift (p i) (h.1 i)) (shift t l.1) l.2 h.2.2

theorem scM_rdT {I : Type} [Fintype I] [DecidableEq I] :
    ∀ (k : ℕ) (p : I → Owner) (t : Owner) (s : PtM k) (d : I → Tape k) (sig : I → PWL.SigL),
      scM k p t s (PWP.rdT k d sig) = scr scQ P512E.ls k p t (toP k s) d
  | 0, _, _, _, _, _ => rfl
  | k + 1, p, t, s, d, sig => by
    change sc8 scQ (clA p t).card (frc p t s.1 (fun i => (d i).1.1) (fun i => (d i).1.2)) +
      scM k (fun i => shift (p i) (d i).1.1) (shift t s.1) s.2 (PWP.rdT k (fun i => (d i).2) sig) = _
    rw [scM_rdT k]; rfl

theorem cM_rdT {I : Type} [Fintype I] [DecidableEq I] :
    ∀ (k : ℕ) (p : I → Owner) (t : Owner) (s : PtM k) (d : I → Tape k) (sig : I → PWL.SigL),
      cM PWL.cL k p t s (PWP.rdT k d sig) =
        pre k p t (toP k s) d * PWL.cL (fun i => PWF.endO k (p i) (d i)) (PWF.endP k t (toP k s)) sig
  | 0, _, _, _, _, _ => by simp [cM, PWP.rdT, pre, PWF.endO, PWF.endP]
  | k + 1, p, t, s, d, sig => by
    change frc p t s.1 (fun i => (d i).1.1) (fun i => (d i).1.2) *
      cM PWL.cL k (fun i => shift (p i) (d i).1.1) (shift t s.1) s.2 (PWP.rdT k (fun i => (d i).2) sig) = _
    rw [cM_rdT k, ← mul_assoc]; rfl

/-- Diagonal middle-round second moment restricted to `K ≤ scM`. -/
noncomputable def diagHi {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (cL : (I → Owner) → Owner → Λ → ℚ) (k K : ℕ) (p : I → Owner) (t : Owner) : ℚ :=
  umean (TpM I Λ k) fun h => umean (PtM k) fun s =>
    if K ≤ scM k p t s h then cM cL k p t s h ^ 2 else 0

/-- Round-2 value dropping same-path diagonal when `scM < K`. -/
noncomputable def phiL {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (cL : (I → Owner) → Owner → Λ → ℚ) (k K : ℕ) (p : I → Owner) (t t' : Owner) : ℚ :=
  if t = t' then diagHi cL k K p t + midX cL k p t else midV cL k p t t'

/-- Light-filtered pair sum of one load. -/
noncomputable def pairSumL {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (n g k K : ℕ) (cL : (I → Owner) → Owner → Λ → ℚ) : ℚ :=
  pairRound0 (n := n) g (pairRound1 (phiL cL k K)) (ownRound1 (phiL cL k K) (midX cL k))

/-- Two model paths share the exact same round-2 owner and middle path. -/
def same2M {n g k : ℕ} (t t' : Pth0 n g k) : Prop :=
  nx1 (nx0 t.1 t.2.1) t.2.2.1 = nx1 (nx0 t'.1 t'.2.1) t'.2.2.1 ∧ t.2.2.2 = t'.2.2.2

/-- Middle-round score of a model path `t : Pth0 n g k`. -/
noncomputable def sc2M {I Λ : Type} [Fintype I] [DecidableEq I] {n g k : ℕ}
    (p : I → Own0 n g) (r : I → L16) (h : (I → L16) × (I → Wd1) × TpM I Λ k) (t : Pth0 n g k) : ℕ :=
  scM k (fun i => nx1 (nx0 (p i) (r i)) (h.1 i)) (nx1 (nx0 t.1 t.2.1) t.2.2.1) t.2.2.2 h.2.2

theorem phiL_self_eq {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (cL : (I → Owner) → Owner → Λ → ℚ) (k K : ℕ) (p : I → Owner) (t : Owner) :
    phiL cL k K p t t = umean (TpM I Λ k) fun h => umean (PtM k) fun s => ∑ s' : PtM k,
      if s' = s ∧ scM k p t s h < K then 0 else cM cL k p t s h * cM cL k p t s' h := by
  unfold phiL diagHi
  rw [if_pos rfl, midX_eq]
  unfold ownF
  rw [← umean_add]
  refine umean_congr fun h => ?_
  rw [← umean_add]
  refine umean_congr fun s => ?_
  have h1 : (if K ≤ scM k p t s h then cM cL k p t s h ^ 2 else 0) =
      ∑ s' : PtM k, if s' = s then (if K ≤ scM k p t s h then cM cL k p t s h * cM cL k p t s' h else 0) else 0 := by
    rw [Finset.sum_ite_eq' univ s]
    simp only [mem_univ, if_true, sq]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  by_cases hs : s' = s
  · subst hs; by_cases hk : scM k p t s' h < K <;> simp [hk, show ¬ K ≤ scM k p t s' h ↔ scM k p t s' h < K by omega]
  · simp [hs]

theorem pairSumL_paths {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ] {n g : ℕ}
    (k K : ℕ) (cL : (I → Owner) → Owner → Λ → ℚ) :
    pairSumL (I := I) n g k K cL =
      umean (I → Own0 n g) fun p => umean (I → L16) fun r => umean (I → Wd0) fun v =>
      umean ((I → L16) × (I → Wd1) × TpM I Λ k) fun h =>
      umean (Pth0 n g k) fun t => ∑ t',
        if t' = t ∨ (same2M t t' ∧ sc2M p r h t < K) then 0 else cov0 cL p r v h t * cov0 cL p r v h t' := by
  have eV : ∀ (p : I → Own1 n) (t t' : Own1 n),
      pairRound1 (phiL cL k K) p t t' =
        umean ((I → L16) × (I → Wd1) × TpM I Λ k) fun h =>
        umean (L16 × PtM k) fun s => ∑ s' : L16 × PtM k,
          if nx1 t s.1 = nx1 t' s'.1 ∧ s'.2 = s.2 ∧ scM k (fun i => nx1 (p i) (h.1 i)) (nx1 t s.1) s.2 h.2.2 < K
          then 0 else ext frc1 nx1 (cM cL k) p t s h * ext frc1 nx1 (cM cL k) p t' s' h := fun p t t' => by
    unfold pairRound1
    rw [umean_prod]
    refine umean_congr fun r1 => ?_
    rw [umean_prod]
    refine umean_congr fun v1 => ?_
    have sw1 := swapAll (A := L16) (S := PtM k) (Ω := TpM I Λ k) fun l m s s' hM =>
      if nx1 t l = nx1 t' m ∧ s' = s ∧ scM k (fun i => nx1 (p i) (r1 i)) (nx1 t l) s hM < K
      then 0
      else (frc1 p t l r1 v1 * cM cL k (fun i => nx1 (p i) (r1 i)) (nx1 t l) s hM) *
        (frc1 p t' m r1 v1 * cM cL k (fun i => nx1 (p i) (r1 i)) (nx1 t' m) s' hM)
    refine Eq.trans ?_ sw1
    refine umean_congr fun l => sum_congr rfl fun m _ => ?_
    by_cases hnx : nx1 t l = nx1 t' m
    · rw [hnx, phiL_self_eq, ← umean_mul_left]
      refine umean_congr fun hM => ?_
      rw [← umean_mul_left]
      refine umean_congr fun s => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      simp only [true_and]; split_ifs <;> ring
    · unfold phiL; rw [if_neg hnx, midV_eq]
      unfold pairF; rw [← umean_mul_left]
      refine umean_congr fun hM => ?_
      rw [← umean_mul_left]
      refine umean_congr fun s => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      simp only [hnx, false_and, if_false]; ring
  have eX : ∀ (p : I → Own1 n) (t : Own1 n),
      ownRound1 (phiL cL k K) (midX cL k) p t =
        umean ((I → L16) × (I → Wd1) × TpM I Λ k) fun h =>
        umean (L16 × PtM k) fun s => ∑ s' : L16 × PtM k,
          if s' = s then 0 else ext frc1 nx1 (cM cL k) p t s h * ext frc1 nx1 (cM cL k) p t s' h := fun p t => by
    unfold ownRound1
    rw [umean_prod]
    refine umean_congr fun r1 => ?_
    rw [umean_prod]
    refine umean_congr fun v1 => ?_
    have sw1 := swapAll (A := L16) (S := PtM k) (Ω := TpM I Λ k) fun l m s s' hM =>
      if (m, s') = (l, s) then 0
      else (frc1 p t l r1 v1 * cM cL k (fun i => nx1 (p i) (r1 i)) (nx1 t l) s hM) *
        (frc1 p t m r1 v1 * cM cL k (fun i => nx1 (p i) (r1 i)) (nx1 t m) s' hM)
    refine Eq.trans ?_ sw1
    refine umean_congr fun l => sum_congr rfl fun m _ => ?_
    have hnx : nx1 t l = nx1 t m ↔ m = l := by rw [nx_eq]; simp [eq_comm]
    by_cases hml : m = l
    · subst hml
      beta_reduce
      rw [if_pos rfl, midX_eq]; unfold ownF
      rw [← umean_mul_left]; refine umean_congr fun hM => ?_
      rw [← umean_mul_left]; refine umean_congr fun s => ?_
      rw [mul_sum]; refine sum_congr rfl fun s' _ => ?_
      simp only [Prod.mk.injEq, true_and]; split_ifs <;> ring
    · beta_reduce
      rw [if_neg (show ¬ nx1 t l = nx1 t m by rwa [hnx])]
      unfold phiL; rw [if_neg (show ¬ nx1 t l = nx1 t m by rwa [hnx]), midV_eq]; unfold pairF
      rw [← umean_mul_left]; refine umean_congr fun hM => ?_
      rw [← umean_mul_left]; refine umean_congr fun s => ?_
      rw [mul_sum]; refine sum_congr rfl fun s' _ => ?_
      simp only [Prod.mk.injEq, hml, false_and, if_false]; ring
  unfold pairSumL pairRound0
  refine umean_congr fun p => umean_congr fun r => umean_congr fun v => ?_
  have sw := swapAll (A := Own0 n g × L16) (S := L16 × PtM k) (Ω := (I → L16) × (I → Wd1) × TpM I Λ k) fun z z' s s' h =>
    if (z', s') = (z, s) ∨ (nx1 (nx0 z.1 z.2) s.1 = nx1 (nx0 z'.1 z'.2) s'.1 ∧ s.2 = s'.2 ∧
        scM k (fun i => nx1 (nx0 (p i) (r i)) (h.1 i)) (nx1 (nx0 z.1 z.2) s.1) s.2 h.2.2 < K) then 0
    else frc0 p z.1 z.2 r v * ext frc1 nx1 (cM cL k) (fun i => nx0 (p i) (r i)) (nx0 z.1 z.2) s h *
      (frc0 p z'.1 z'.2 r v * ext frc1 nx1 (cM cL k) (fun i => nx0 (p i) (r i)) (nx0 z'.1 z'.2) s' h)
  refine Eq.trans ?_ (sw.trans (umean_congr fun h => ?_))
  · refine Eq.trans ?_ (umean_prod _).symm
    refine umean_congr fun t => umean_congr fun l => ?_
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine sum_congr rfl fun t' _ => sum_congr rfl fun m _ => ?_
    by_cases e : t' = t ∧ m = l
    · obtain ⟨rfl, rfl⟩ := e
      simp only [and_self, if_true, eX, ← umean_mul_left, mul_sum]
      refine umean_congr fun h => umean_congr fun s => sum_congr rfl fun s' _ => ?_
      by_cases hs : s' = s
      · simp [hs]
      · have hne : ¬ (nx1 (nx0 t' m) s.1 = nx1 (nx0 t' m) s'.1 ∧ s.2 = s'.2) := by
          intro ⟨h1, h2⟩; rw [nx_eq] at h1; exact hs (Prod.ext h1.2.symm h2.symm)
        simp only [Prod.mk.injEq, true_and, hs, false_or, if_false]
        rw [if_neg (by tauto)]; ring
    · rw [if_neg e, eV]
      rw [← umean_mul_left]
      refine umean_congr fun h => ?_
      rw [← umean_mul_left]
      refine umean_congr fun s => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      have hz : (t', m) ≠ (t, l) := by intro h; simp only [Prod.mk.injEq] at h; exact e h
      simp only [Prod.mk.injEq, hz, false_and, false_or]
      have heq : (nx1 (nx0 t l) s.1 = nx1 (nx0 t' m) s'.1 ∧ s'.2 = s.2 ∧
            scM k (fun i => nx1 (nx0 (p i) (r i)) (h.1 i)) (nx1 (nx0 t l) s.1) s.2 h.2.2 < K) ↔
          (nx1 (nx0 t l) s.1 = nx1 (nx0 t' m) s'.1 ∧ s.2 = s'.2 ∧
            scM k (fun i => nx1 (nx0 (p i) (r i)) (h.1 i)) (nx1 (nx0 t l) s.1) s.2 h.2.2 < K) := by
        constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b.symm, c⟩
      rw [if_congr heq rfl rfl]; split_ifs <;> ring
  · rw [← umean_equiv (Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM k))]
    refine umean_congr fun z => ?_
    rw [← Equiv.sum_comp (Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM k))]
    refine sum_congr rfl fun z' _ => ?_
    simp only [(Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM k)).injective.eq_iff]
    refine if_congr (or_congr (by simp only [Prod.mk.eta]) ?_) rfl rfl
    unfold same2M sc2M
    simp only [Equiv.prodAssoc_apply, and_assoc]

theorem same2M_iff {n g k : ℕ} (t t' : Pth0 n g k) :
    same2M t t' ↔ t.1.1.val % 2 = t'.1.1.val % 2 ∧ t.2.1 = t'.2.1 ∧ t.2.2.1 = t'.2.2.1 ∧ t.2.2.2 = t'.2.2.2 := by
  unfold same2M nx1 nx0
  simp only [Prod.mk.injEq, Fin.ext_iff]
  have h1 := t.2.1.isLt; have h2 := t'.2.1.isLt
  have h3 := t.2.2.1.isLt; have h4 := t'.2.2.1.isLt
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩
    exact ⟨by omega, by omega, by omega, d⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨by omega, by omega, by omega⟩, d⟩

theorem card_same2M {go g k : ℕ} (hgo : 1 ≤ go) (hg : 1 ≤ g) (t : Pth0 (go * 2) g k) :
    (univ.filter fun t' : Pth0 (go * 2) g k => t' ≠ t ∧ same2M t t').card = go * g - 1 := by
  have hmem : t ∈ univ.filter (fun t' : Pth0 (go * 2) g k => same2M t t') := by
    rw [mem_filter]; exact ⟨mem_univ _, rfl, rfl⟩
  have hsub : (univ.filter fun t' : Pth0 (go * 2) g k => t' ≠ t ∧ same2M t t') =
      (univ.filter fun t' : Pth0 (go * 2) g k => same2M t t').erase t := by
    ext t'; simp only [mem_filter, mem_univ, true_and, mem_erase]
  rw [hsub, card_erase_of_mem hmem]
  have hcard : (univ.filter fun t' : Pth0 (go * 2) g k => same2M t t').card = go * g := by
    have hu : (univ : Finset (Fin go × Fin g)).card = go * g := by simp
    rw [← hu]
    refine Finset.card_bij (fun (t' : Pth0 (go * 2) g k) _ => ((⟨t'.1.1.val / 2, by have := t'.1.1.isLt; omega⟩ : Fin go), t'.1.2))
      (fun _ _ => mem_univ _) ?_ ?_
    · intro a ha b hb heq
      simp only [mem_filter, mem_univ, true_and, same2M_iff] at ha hb
      simp only [Prod.mk.injEq, Fin.ext_iff] at heq
      have hwa : a.1.1 = b.1.1 := Fin.ext (by omega)
      have h1 : a.1 = b.1 := Prod.ext hwa (Fin.ext heq.2)
      exact Prod.ext h1 (Prod.ext (ha.2.1.symm.trans hb.2.1) (Prod.ext (ha.2.2.1.symm.trans hb.2.2.1) (ha.2.2.2.symm.trans hb.2.2.2)))
    · rintro ⟨q, e⟩ _
      let w' : Fin (go * 2) := ⟨2 * q.val + t.1.1.val % 2, by have := q.isLt; omega⟩
      let t' : Pth0 (go * 2) g k := ((w', e), t.2.1, t.2.2.1, t.2.2.2)
      refine ⟨t', ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, same2M_iff, t', w', and_true]
        have hm2 : t.1.1.val % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm2]
      · simp only [Prod.mk.injEq, Fin.ext_iff, t', w', and_true]
        have hm2 : t.1.1.val % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm2, add_zero]
  rw [hcard]

end PWS
end

/-! ### Part 4: Bridge `CodeWTQ`/`CodeWTR` to `SplitLe` (`PWP` & `P512K`) -/

section
namespace PWP
set_option linter.unusedSectionVars false
attribute [local instance 10] Classical.propDecidable
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open Finset
open P512S hiding Pth APg Bd ChkL DW F2 Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT base_ok cC cM card_wd cks_spec cksq_spec count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dig dig_le expand fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg roots_le round_law rounds_ok run_sound sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq step_ok sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open ShrincsGolfCandidate.CodeW (Choice Pth pathCov SplitLe pathCov_nn)
open PWF (Cs pT tp tpP dw de dat um_dat um_fp um_bij lf16 lf8 wd0 wd1 wd2 scH scH2 mkTab wt_of_tab PathLeFrac amgmLo_real)
open PWE (mB okB MBFLo)
open P512E (At2w)

/-- Two real paths share the same round-2 owner and middle-round path. -/
def same2 {U m ng g : ℕ} [NeZero U] (h : Cs U m ng g) (k : ℕ) (p p' : Pth U) : Prop :=
  same2M (mP h k p) (mP h k p')

theorem same2_symm {U m ng g : ℕ} [NeZero U] (h : Cs U m ng g) {k : ℕ} {p p' : Pth U} (hs : same2 h k p p') : same2 h k p' p :=
  ⟨hs.1.symm, hs.2.symm⟩

theorem ptM_eq_tpP (c : Choice) : ∀ k r, PWS.toP k (ptM k r c) = tpP k r c
  | 0, _ => rfl
  | k + 1, r => congrArg (lf8 c r, ·) (ptM_eq_tpP c k (r + 1))

theorem sc2M_real {I : Type} [Fintype I] [DecidableEq I] {U m ng g : ℕ} [NeZero U]
    (h : Cs U m ng g) (k : ℕ) (H : I → Choice) (p : Pth U) :
    sc2M (fun i => ow0 h (H i)) (fun i => lf16 (H i) 0) (fun i => lf16 (H i) 1, fun i => wd1 (H i), tpM k 2 H) (mP h k p) =
      scH2 h k H p := by
  unfold sc2M mP scH2
  dsimp only
  simp only [nx1_real h]
  rw [← rdT_tp H k 2, scM_rdT, ptM_eq_tpP]

theorem same2_scH2 {I : Type} [Fintype I] [DecidableEq I] {U m ng g : ℕ} [NeZero U]
    (h : Cs U m ng g) {k : ℕ} (H : I → Choice) {p p' : Pth U} (hs : same2 h k p p') :
    scH2 h k H p = scH2 h k H p' := by
  rw [← sc2M_real h k H p, ← sc2M_real h k H p']
  unfold sc2M
  rw [hs.1, hs.2]

theorem card_same2 {U m go g : ℕ} [NeZero U] (h : Cs U m (go * 2) g) {k : ℕ} (hk : 2 + k = 14) (hgo : 1 ≤ go) (hg : 1 ≤ g) (p : Pth U) :
    (univ.filter fun p' : Pth U => p' ≠ p ∧ same2 h k p p').card = go * g - 1 := by
  have hb := mP_bij h hk
  have hc := card_same2M hgo hg (mP h k p)
  rw [← hc]
  refine Finset.card_bij (fun p' _ => mP h k p') (fun p' hp' => ?_) (fun a _ b _ e => hb.1 e) (fun t' ht' => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hp' ⊢
    exact ⟨fun e => hp'.1 (hb.1 e), hp'.2⟩
  · obtain ⟨p', rfl⟩ := hb.2 t'
    simp only [mem_filter, mem_univ, true_and] at ht' ⊢
    exact ⟨p', ⟨fun e => ht'.1 (congrArg _ e), ht'.2⟩, rfl⟩

/-- Filtered real pair sum equals `pairSumL` (general `k` so `TpM`/`Pth0` stay opaque!). -/
theorem pairL_real {I : Type} [Fintype I] [DecidableEq I] {U m ng g : ℕ} [NeZero U]
    (h : Cs U m ng g) {k : ℕ} (hk : 2 + k = 14) (K : ℕ) :
    umean (I → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p ∨ (same2 h k p p' ∧ scH2 h k H p < K) then 0 else pathCov U (Set.range H) p * pathCov U (Set.range H) p') =
    pairSumL (I := I) ng g k K PWL.cL := by
  rw [pairSumL_paths]
  let G : (I → Own0 ng g) → (I → L16) → (I → Wd0) → (I → L16) × (I → Wd1) × TpM I (I → PWL.SigL) k → ℚ := fun p r v x =>
    umean (Pth0 ng g k) fun t => ∑ t', if t' = t ∨ (same2M t t' ∧ sc2M p r x t < K) then 0 else cov0 PWL.cL p r v x t * cov0 PWL.cL p r v x t'
  let F : (I → PWF.Dt ng g k) → ℚ := fun D => G (fun i => ((D i).1, (D i).2.2.1.1)) (fun i => (D i).2.1) (fun i => (D i).2.2.1.2)
    (fun i => (D i).2.2.2.1.1.1, fun i => (D i).2.2.2.1.1.2, rdT k (fun i => (D i).2.2.2.1.2) fun i => (D i).2.2.2.2)
  have b := mP_bij h hk
  have e : ∀ H : I → Choice, (umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p ∨ (same2 h k p p' ∧ scH2 h k H p < K) then 0 else pathCov U (Set.range H) p * pathCov U (Set.range H) p') =
      F fun i => dat h k (H i) := fun H => by
    change _ = G (fun i => ow0 h (H i)) (fun i => lf16 (H i) 0) (fun i => wd0 (H i))
      (fun i => lf16 (H i) 1, fun i => wd1 (H i), rdT k (fun i => tp k 2 (H i)) fun i => PWL.lst (H i))
    rw [rdT_tp]
    refine Eq.trans ?_ (um_bij b _).symm
    refine umean_congr fun p => ?_
    rw [← (Equiv.ofBijective _ b).sum_comp]
    refine sum_congr rfl fun p' _ => ?_
    simp only [Equiv.ofBijective_apply, b.1.eq_iff, cov_real h hk, sc2M_real h k H p]; rfl
  rw [umean_congr e, um_dat h hk F]
  have s1 : ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℚ),
      (umean A fun a => umean B fun b => umean C fun c => f a b c) = umean B fun b => umean A fun a => umean C fun c => f a b c :=
    fun A B C _ _ _ f => umean_comm _
  have e3 : ∀ (w : I → Fin ng) (r : I → L16) (z : I → Fin g × Wd0),
      (umean (PWE.Th1 I k) fun θ => umean (I → PWL.SigL) fun s => F fun i => (w i, r i, z i, (θ.1 i, θ.2 i), s i)) =
      umean ((I → L16) × (I → Wd1) × TpM I (I → PWL.SigL) k) (G (fun i => (w i, (z i).1)) r fun i => (z i).2) := fun w r z => by
    rw [umean_prod, um_fp, umean_prod]
    refine umean_congr fun a => ?_
    rw [umean_prod]
    exact umean_congr fun c => um_rdT k fun x => G (fun i => (w i, (z i).1)) r (fun i => (z i).2) (a, c, x)
  refine (umean_congr fun w => umean_congr fun r => umean_congr fun z => e3 w r z).trans ?_
  rw [um_fp]
  refine umean_congr fun w => ?_
  refine Eq.trans (umean_congr fun r => um_fp _) ?_
  exact s1 _ _ _ _

/-- **AM-GM split of the weighted pair sum**: `S2 ≥ K` (or distinct round-2 path) + `(go*g - 1) * E[1_{S2 < K} * (wt * cov)^2]`. -/
theorem amgm_pair_split {U m go g q K : ℕ} [NeZero U] (h : Cs U m (go * 2) g) (hgo : 1 ≤ go) (hg : 1 ≤ g)
    (wt : (Fin q → Choice) → Pth U → ℚ) (hw : ∀ H p, 0 ≤ wt H p ∧ wt H p ≤ 1) :
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p then 0 else (wt H p * pathCov U (Set.range H) p) * (wt H p' * pathCov U (Set.range H) p')) ≤
    pairSumL (I := Fin q) (go * 2) g 12 K PWL.cL +
      ((go * g - 1 : ℕ) : ℚ) * umean (Fin q → Choice) (fun H => umean (Pth U) fun p =>
        if scH2 h 12 H p < K then (wt H p * pathCov U (Set.range H) p) ^ 2 else 0) := by
  rw [← pairL_real h (k := 12) rfl K, ← umean_mul_left, ← umean_add]
  refine umean_mono fun H => ?_
  rw [← umean_mul_left, ← umean_add]
  unfold umean
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [sum_add_distrib, ← mul_sum]
  let f : Pth U → ℚ := fun p => wt H p * pathCov U (Set.range H) p
  have hf_le : ∀ p, 0 ≤ f p ∧ f p ≤ pathCov U (Set.range H) p := fun p => by
    have hpc := pathCov_nn U (Set.range H) p
    have hwp := hw H p
    exact ⟨mul_nonneg hwp.1 hpc, by nlinarith⟩
  have hpt : ∀ p p' : Pth U,
      (if p' = p then 0 else f p * f p') ≤
      (if p' = p ∨ (same2 h 12 p p' ∧ scH2 h 12 H p < K) then 0 else pathCov U (Set.range H) p * pathCov U (Set.range H) p') +
      (if p' ≠ p ∧ same2 h 12 p p' ∧ scH2 h 12 H p < K then (f p ^ 2 + f p' ^ 2) / 2 else 0) := fun p p' => by
    by_cases heq : p' = p
    · simp [heq]
    · by_cases hs : same2 h 12 p p' ∧ scH2 h 12 H p < K
      · simp only [heq, hs, or_true, ne_eq, not_false_eq_true, true_and, if_true, if_false, zero_add]
        have : 0 ≤ (f p - f p') ^ 2 := sq_nonneg _
        linarith
      · simp only [heq, hs, or_false, ne_eq, not_false_eq_true, true_and, if_false, add_zero]
        exact mul_le_mul (hf_le p).2 (hf_le p').2 (hf_le p').1 (pathCov_nn U (Set.range H) p)
  have hsum_le : ∑ p : Pth U, ∑ p' : Pth U, (if p' = p then 0 else f p * f p') ≤
      (∑ p : Pth U, ∑ p' : Pth U, if p' = p ∨ (same2 h 12 p p' ∧ scH2 h 12 H p < K) then 0 else pathCov U (Set.range H) p * pathCov U (Set.range H) p') +
      (∑ p : Pth U, ∑ p' : Pth U, if p' ≠ p ∧ same2 h 12 p p' ∧ scH2 h 12 H p < K then (f p ^ 2 + f p' ^ 2) / 2 else 0) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun p' _ => hpt p p'
  refine hsum_le.trans (le_of_eq ?_)
  congr 1
  have hsym : ∀ p p' : Pth U,
      (p' ≠ p ∧ same2 h 12 p p' ∧ scH2 h 12 H p < K) ↔ (p ≠ p' ∧ same2 h 12 p' p ∧ scH2 h 12 H p' < K) := fun p p' => by
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a.symm, same2_symm h b, by rwa [← same2_scH2 h H b]⟩
    · rintro ⟨a, b, c⟩; exact ⟨a.symm, same2_symm h b, by rwa [← same2_scH2 h H b]⟩
  have h1 : (∑ p : Pth U, ∑ p' : Pth U, if p' ≠ p ∧ same2 h 12 p p' ∧ scH2 h 12 H p < K then (f p ^ 2 + f p' ^ 2) / 2 else 0) =
      (∑ p : Pth U, ∑ p' : Pth U, if p' ≠ p ∧ same2 h 12 p p' ∧ scH2 h 12 H p < K then f p ^ 2 / 2 else 0) +
      (∑ p : Pth U, ∑ p' : Pth U, if p' ≠ p ∧ same2 h 12 p p' ∧ scH2 h 12 H p < K then f p' ^ 2 / 2 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p' _ => ?_
    split_ifs <;> ring
  have h2 : (∑ p : Pth U, ∑ p' : Pth U, if p' ≠ p ∧ same2 h 12 p p' ∧ scH2 h 12 H p < K then f p' ^ 2 / 2 else 0) =
      ∑ p : Pth U, ∑ p' : Pth U, if p' ≠ p ∧ same2 h 12 p p' ∧ scH2 h 12 H p < K then f p ^ 2 / 2 else 0 := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => ?_
    rw [if_congr (hsym p' p) rfl rfl]
  rw [h1, h2, ← two_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hk : scH2 h 12 H p < K
  · simp only [hk, and_true, if_true]
    rw [← Finset.sum_filter, Finset.sum_const, card_same2 h (k := 12) rfl hgo hg p, nsmul_eq_mul]
    ring
  · simp only [hk, and_false, if_false, sum_const_zero, mul_zero]

/-- Kernel check that `VL` upper-bounds `diagHi(MB, K) / 2^165 + O / 2^eO` at scale `2^eV`. -/
noncomputable def ckVL (q K eO eV : ℕ) (MB O VL : List (List (List ℕ))) : Bool :=
  let M := max 165 (max eO eV)
  let s1 := M - 165
  let s2 := M - eO
  let s3 := M - eV
  let B := 2 ^ 313 - 1
  let m := 2 ^ (313 * (51 - K)) - 1
  (List.range (min q 8 + 1)).all fun c =>
    (List.range (q - c + 1)).all fun b =>
      (List.range (q - c - b + 1)).all fun h =>
        let v := P512E.ssum B 0 m (P512S.at3' MB c b h)
        let o := P512S.at3' O c b h
        let vl := P512S.at3' VL c b h
        Nat.ble (v * 2 ^ s1 + o * 2 ^ s2) (vl * 2 ^ s3)

theorem ckVL_at {q K eO eV : ℕ} {MB O VL : List (List (List ℕ))} (hck : ckVL q K eO eV MB O VL = true)
    {c b h : ℕ} (hc : c ≤ 8) (hq : c + b + h ≤ q) :
    let M := max 165 (max eO eV)
    P512E.ssum (2 ^ 313 - 1) 0 (2 ^ (313 * (51 - K)) - 1) (P512S.at3' MB c b h) * 2 ^ (M - 165) +
      P512S.at3' O c b h * 2 ^ (M - eO) ≤ P512S.at3' VL c b h * 2 ^ (M - eV) := by
  unfold ckVL at hck
  simp only [List.all_eq_true, List.mem_range] at hck
  exact Nat.le_of_ble_eq_true (hck c (by omega) b (by omega) h (by omega))

private theorem ptM_nonempty : ∀ k, Nonempty (PtM k)
  | 0 => ⟨()⟩
  | k + 1 => ⟨(0, (ptM_nonempty k).some)⟩

/-- `diagHi` is bounded by the `K..50` slot sum of `MB_q` (general `k` so `Tape`/`PtM` stay opaque!). -/
theorem diagHi_le_k {I : Type} [Fintype I] [DecidableEq I] {q K k : ℕ} (hk : k = 12) (hq : q ≤ 28) (hK : K ≤ 50)
    (hI : Fintype.card I = q) {MB : List (List (List ℕ))} (hMB : At2w mB q MB) (p : I → Owner) (t : Owner) :
    diagHi PWL.cL k K p t ≤
      ((P512E.ssum (2 ^ 313 - 1) 0 (2 ^ (313 * (51 - K)) - 1)
        (P512S.at3' MB (min (sA p t) 8) (sA p t + sB p t - min (sA p t) 8) (sH p t)) : ℕ) : ℚ) / 2 ^ 165 := by
  unfold diagHi
  rw [← um_rdT k]
  have hstep : ∀ d : I → Tape k,
      (umean (I → PWL.SigL) fun sig => umean (PtM k) fun s =>
        if K ≤ scM k p t s (rdT k d sig) then cM PWL.cL k p t s (rdT k d sig) ^ 2 else 0) =
      umean (PtM k) fun s =>
        if K ≤ PWS.scr PWS.scQ P512E.ls k p t (PWS.toP k s) d then PWS.pre k p t (PWS.toP k s) d ^ 2 * PWL.r2 (PWS.load k p t (PWS.toP k s) d) else 0 := fun d => by
    rw [umean_comm]
    refine umean_congr fun s => ?_
    simp only [scM_rdT, cM_rdT, mul_pow]
    by_cases hks : K ≤ PWS.scr PWS.scQ P512E.ls k p t (PWS.toP k s) d
    · simp only [hks, if_true]
      rw [umean_mul_left, PWF.load_end]
      have hL := PWL.lastP_same (fun i => PWF.endO k (p i) (d i)) (PWF.endP k t (toP k s))
      unfold PWL.lastP sA at hL
      simp only [sq] at hL ⊢
      rw [hL]
    · simp [hks, umean_const]
  rw [umean_congr hstep, umean_comm]
  have ne : Nonempty (PtM k) := ptM_nonempty k
  refine le_trans (umean_mono (g := fun _ => _) fun s => ?_) (umean_const _ _).le
  have h1 := card_le_card (P512S.clA_sub p t)
  have h2 := card_le_card (P512S.clG_sub p t)
  have h3 : (clL p t).card ≤ q := hI ▸ card_le_univ _
  dsimp only [sA, sB, sH] at *
  set c := min (clA p t).card 8
  set b := (clG p t).card - c
  set h := (clL p t).card - (clG p t).card
  have hcb_le : c ≤ 8 ∧ c + b + h ≤ q := by omega
  have hat : P512S.at3' MB c b h = P512E.pkD 313 51 (P512E.U2G mB q c b h) := by
    unfold At2w P512E.RepE at hMB
    rw [hMB]
    unfold P512S.at3'
    rw [P512E.nth_rl _ _ (by omega),
      P512E.nth_rl _ _ (by omega),
      P512E.nth_rl _ _ (by omega)]
    rfl
  have hmass : ∑ i ∈ range 51, P512E.U2G mB q c b h i < 2 ^ 313 - 1 := by
    have hm := PWE.U2_mass (q := q) okB hq c b h
    have h0 := okB.m0
    change ∑ i ∈ range 51, P512E.U2G mB q c b h i ≤ P512S.mN 51 165 12 at hm
    change 2 * (2 * P512S.mN 51 165 12 + 51) + 51 < 2 ^ 313 - 1 at h0
    omega
  have hb_eq : #(clA p t) + (#(clG p t) - #(clA p t)) - c = b := by omega
  rw [hb_eq, hat, P512E.ssum_ok (by omega : 0 + (51 - K) ≤ 51) hmass]
  simp only [show 51 - 0 - (51 - K) = K by omega, Nat.cast_sum, sum_div]
  have hpt_sum : ∀ d : I → Tape k,
      (if K ≤ PWS.scr PWS.scQ P512E.ls k p t (PWS.toP k s) d then PWS.pre k p t (PWS.toP k s) d ^ 2 * PWL.r2 (PWS.load k p t (PWS.toP k s) d) else 0) =
      ∑ i ∈ range (51 - K), if min (PWS.scr PWS.scQ P512E.ls k p t (PWS.toP k s) d) 50 = K + i
        then PWS.pre k p t (PWS.toP k s) d ^ 2 * PWL.r2 (PWS.load k p t (PWS.toP k s) d) else 0 := fun d => by
    by_cases hks : K ≤ PWS.scr PWS.scQ P512E.ls k p t (PWS.toP k s) d
    · rw [if_pos hks]
      have hidx : min (PWS.scr PWS.scQ P512E.ls k p t (PWS.toP k s) d) 50 - K ∈ range (51 - K) := mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (min (PWS.scr PWS.scQ P512E.ls k p t (PWS.toP k s) d) 50 - K)]
      · rw [if_pos (by omega)]
      · intro i _ hne; rw [if_neg (by omega)]
      · intro habs; exact absurd hidx habs
    · rw [if_neg hks]
      exact (Finset.sum_eq_zero fun i _ => if_neg (by omega)).symm
  rw [umean_congr hpt_sum, umean_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [le_div_iff₀ (by positivity)]
  have hr := PWS.rounds_ok (I := I) hI (by decide) okB.L0 (okB.law.mono hq) (fun s x hs => okB.r8 s x (hs.trans hq))
    (fun s c x e hs => okB.top s c x e (hs.trans hq)) (T := fun c => P512S.slot mB.W0 (ShrincsGolfCandidate.M167_2832.SplitFast.nth 0 mB.T c))
    (fun a ha => okB.last a (ha.trans hq)) k p t (PWS.toP k s) (K + i) (by rw [show mB.p = 1 from rfl]; omega)
  have hL : mB.L = PWL.r2 := rfl
  have hp : mB.p + 1 = 2 := rfl
  have hE : mB.E = 165 := rfl
  rw [hL, hp, hE] at hr
  unfold PWS.mom at hr
  refine (le_of_eq ?_).trans (hr.trans (le_of_eq ?_))
  · congr 1; exact umean_congr fun a => by dsimp only; split_ifs <;> rfl
  · congr 1; unfold P512E.U2G; rw [if_pos hcb_le, hk]; rfl

/-- `diagHi` at `k = 12` bounded by the `K..50` slot sum of `MB_q`. -/
theorem diagHi_le {I : Type} [Fintype I] [DecidableEq I] {q K : ℕ} (hq : q ≤ 28) (hK : K ≤ 50)
    (hI : Fintype.card I = q) {MB : List (List (List ℕ))} (hMB : At2w mB q MB) (p : I → Owner) (t : Owner) :
    diagHi PWL.cL 12 K p t ≤
      ((P512E.ssum (2 ^ 313 - 1) 0 (2 ^ (313 * (51 - K)) - 1)
        (P512S.at3' MB (min (sA p t) 8) (sA p t + sB p t - min (sA p t) 8) (sH p t)) : ℕ) : ℚ) / 2 ^ 165 :=
  diagHi_le_k rfl hq hK hI hMB p t

/-- Construct `InvP` for `phiL` and `{ S2 q with V := VL }`. -/
theorem invL_of {I : Type} [Fintype I] [DecidableEq I] {q K : ℕ} (h2 : 2 ≤ q) (hq : q ≤ 28) (hK : K ≤ 50)
    (hI : Fintype.card I = q) {MB VL : List (List (List ℕ))} (hMB : At2w mB q MB)
    (hck : ckVL q K (PWS.S2 q).eO (PWS.S2 q).eV MB (PWS.S2 q).O VL = true) :
    InvP q PDW.KT { PWS.S2 q with V := VL } (I := I) (phiL PWL.cL 12 K) (midX PWL.cL 12) := by
  have inv : InvP q PDW.KT (PWS.S2 q) (I := I) (midV PWL.cL 12) (midX PWL.cL 12) :=
    @PWL.mid2_iff I _ _ q (PWS.S2 q) (mid2_all h2 hq) hI
  have hne : ∀ (p : I → Owner) (t t' : Owner), t ≠ t' →
      phiL PWL.cL 12 K p t t' = midV PWL.cL 12 p t t' := fun p t t' h => if_neg h
  refine ⟨?_, ?_, ?_, ?_, inv.mO, ?_, ?_⟩
  · intro p t t' h; rw [hne p t t' (fun e => h (by rw [e]))]; exact inv.dM p t t' h
  · intro p t t' h; rw [hne p t t' (fun e => h (by rw [e]))]; exact inv.dG p t t' h
  · intro p t t' h; rw [hne p t t' (fun e => h (by rw [e]))]; exact inv.dY p t t' h
  · intro p t
    unfold phiL; rw [if_pos rfl]
    have hd := diagHi_le hq hK hI hMB p t
    have ho := inv.mO p t
    have h1 := card_le_card (P512S.clA_sub p t)
    have h2' := card_le_card (P512S.clG_sub p t)
    have h3 : (clL p t).card ≤ q := hI ▸ card_le_univ _
    set c := min (sA p t) 8
    set b := sA p t + sB p t - c
    set h := sH p t
    have hcb : c ≤ 8 ∧ c + b + h ≤ q := by dsimp only [c, b, h, sA, sB, sH] at *; omega
    have hle_nat := ckVL_at hck hcb.1 hcb.2
    set M := max 165 (max (PWS.S2 q).eO (PWS.S2 q).eV)
    have hM1 : 165 ≤ M := le_max_left _ _
    have hM2 : (PWS.S2 q).eO ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM3 : (PWS.S2 q).eV ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hle_q : ((P512E.ssum (2 ^ 313 - 1) 0 (2 ^ (313 * (51 - K)) - 1) (P512S.at3' MB c b h) : ℕ) : ℚ) / 2 ^ 165 +
        tabQ (PWS.S2 q).O (PWS.S2 q).eO (sA p t) (sB p t) (sH p t) ≤
        tabQ VL (PWS.S2 q).eV (sA p t) (sB p t) (sH p t) := by
      unfold tabQ
      change ((P512E.ssum (2 ^ 313 - 1) 0 (2 ^ (313 * (51 - K)) - 1) (P512S.at3' MB c b h) : ℕ) : ℚ) / 2 ^ 165 +
        ((P512S.at3' (PWS.S2 q).O c b h : ℕ) : ℚ) / 2 ^ (PWS.S2 q).eO ≤
        ((P512S.at3' VL c b h : ℕ) : ℚ) / 2 ^ (PWS.S2 q).eV
      have hpos : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
      refine le_of_mul_le_mul_right ?_ hpos
      rw [add_mul]
      have hp1 : (2 : ℚ) ^ M = (2 : ℚ) ^ 165 * (2 : ℚ) ^ (M - 165) := by rw [← pow_add, Nat.add_sub_cancel' hM1]
      have hp2 : (2 : ℚ) ^ M = (2 : ℚ) ^ (PWS.S2 q).eO * (2 : ℚ) ^ (M - (PWS.S2 q).eO) := by rw [← pow_add, Nat.add_sub_cancel' hM2]
      have hp3 : (2 : ℚ) ^ M = (2 : ℚ) ^ (PWS.S2 q).eV * (2 : ℚ) ^ (M - (PWS.S2 q).eV) := by rw [← pow_add, Nat.add_sub_cancel' hM3]
      have h1_c : ((P512E.ssum (2 ^ 313 - 1) 0 (2 ^ (313 * (51 - K)) - 1) (P512S.at3' MB c b h) : ℕ) : ℚ) / 2 ^ 165 * (2 : ℚ) ^ M =
          ((P512E.ssum (2 ^ 313 - 1) 0 (2 ^ (313 * (51 - K)) - 1) (P512S.at3' MB c b h) : ℕ) : ℚ) * (2 : ℚ) ^ (M - 165) := by
        rw [hp1]; field_simp
      have h2_c : ((P512S.at3' (PWS.S2 q).O c b h : ℕ) : ℚ) / 2 ^ (PWS.S2 q).eO * (2 : ℚ) ^ M =
          ((P512S.at3' (PWS.S2 q).O c b h : ℕ) : ℚ) * (2 : ℚ) ^ (M - (PWS.S2 q).eO) := by
        rw [hp2]; field_simp
      have h3_c : ((P512S.at3' VL c b h : ℕ) : ℚ) / 2 ^ (PWS.S2 q).eV * (2 : ℚ) ^ M =
          ((P512S.at3' VL c b h : ℕ) : ℚ) * (2 : ℚ) ^ (M - (PWS.S2 q).eV) := by
        rw [hp3]; field_simp
      rw [h1_c, h2_c, h3_c]
      exact_mod_cast hle_nat
    exact (add_le_add hd ho).trans hle_q
  · intro p t t' h1 h2'; rw [hne p t t' h2']; exact inv.m2 p t t' h1 h2'
  · intro p t t' h1 h2'; rw [hne p t t' (fun e => h2' (by rw [e]))]; exact inv.m1 p t t' h1 h2'

/-- **Round 1 for `phiL` from `Num1` on `S2L = { S2 q with V := VL }`.** -/
theorem val1L_of {I : Type} [Fintype I] [DecidableEq I] {n q K : ℕ}
    (h2 : 2 ≤ q) (hq : q ≤ 28) (hK : K ≤ 50) (hI : Fintype.card I = q)
    {MB VL : List (List (List ℕ))} (hMB : At2w mB q MB)
    (hck : ckVL q K (PWS.S2 q).eO (PWS.S2 q).eV MB (PWS.S2 q).O VL = true)
    {L : L1T} (hL : L.Ok) {D : Dt1} (N : Num1 q { PWS.S2 q with V := VL } L D) :
    Val1 (I := I) (n := n) q D.X (pairRound1 (phiL PWL.cL 12 K)) (ownRound1 (phiL PWL.cL 12 K) (midX PWL.cL 12)) := by
  have : DecidableEq Fam := Classical.decEq _
  obtain ⟨wo, d1, d2⟩ := wt_all h2 hq
  have inv := invL_of h2 hq hK hI hMB hck
  have wo' : WtOk { PWS.S2 q with V := VL } := ⟨wo.e2, wo.e1, wo.b1, wo.f1, wo.o1, wo.b2, wo.f2, wo.o2, wo.p⟩
  have d1' : Dif { PWS.S2 q with V := VL }.f1 { PWS.S2 q with V := VL }.f2 { PWS.S2 q with V := VL }.g1 { PWS.S2 q with V := VL }.g2 := d1
  have d2' : Dif { PWS.S2 q with V := VL }.n1 { PWS.S2 q with V := VL }.n2 { PWS.S2 q with V := VL }.h1 { PWS.S2 q with V := VL }.h2 := d2
  revert N wo' d1' d2' inv
  generalize ({ PWS.S2 q with V := VL } : St) = S
  intro N inv wo d1 d2
  have hF : F1 S ≠ F2 S := Dif.ne d1
  have hG : G1 S ≠ G2 S := Dif.ne d2
  have uF1 : D.u S (F1 S) = D.u1 := if_pos rfl
  have uF2 : D.u S (F2 S) = D.u2 := if_neg hF.symm
  have c16 : (0 : ℚ) < 2 ^ 16 := by positivity
  have dv : ∀ {a b : ℕ}, a ≤ b → (a : ℚ) / 2 ^ 16 ≤ b / 2 ^ 16 := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) c16.le
  have e2 := dv wo.e2; have e1 := dv wo.e1
  have b1 := dv wo.b1; have f1 := dv wo.f1; have o1 := dv wo.o1
  have b2 := dv wo.b2; have f2 := dv wo.f2; have o2 := dv wo.o2
  norm_num at e2 e1 b1 f1 o1 b2 f2 o2
  have nn : ∀ a : ℕ, (0 : ℚ) ≤ a / 65536 := fun a => by positivity
  have g1b : (G1 S).be = S.n1.be / 65536 := by norm_num [G1, famQ]
  have g1f : (G1 S).e1 = S.n1.e1 / 65536 := by norm_num [G1, famQ]
  have g1o : (G1 S).e0 = S.n1.e0 / 65536 := by norm_num [G1, famQ]
  have g2b : (G2 S).be = S.n2.be / 65536 := by norm_num [G2, famQ]
  have g2f : (G2 S).e1 = S.n2.e1 / 65536 := by norm_num [G2, famQ]
  have g2o : (G2 S).e0 = S.n2.e0 / 65536 := by norm_num [G2, famQ]
  have both : ∀ {P : Fam → Prop}, P (G1 S) → P (G2 S) → ∀ g ∈ [G1 S, G2 S], P g := fun h1 h2 g hg => by
    rcases List.mem_pair.mp hg with rfl | rfl; exacts [h1, h2]
  have i2 := PWL.in2_of (κ := 1229 / 1024) (u := D.u S) hI inv N.rW N.rG N.yW N.yG N.cW N.cG wo.p fun f hf => by
    rcases List.mem_pair.mp hf with rfl | rfl
    · change (F1 S).u ≤ D.u S (F1 S) ∧ (F1 S).v ≤ _ * D.u S (F1 S); rw [uF1]; exact N.u1
    · change (F2 S).u ≤ D.u S (F2 S) ∧ (F2 S).v ≤ _ * D.u S (F2 S); rw [uF2]; exact N.u2
  let pk (A B : Tb3) (g : Fam) : Tb3 := if g = G1 S then A else B
  have pk1 : ∀ A B, pk A B (G1 S) = A := fun A B => if_pos rfl
  have pk2 : ∀ A B, pk A B (G2 S) = B := fun A B => if_neg hG.symm
  let fm (A B : Fm0) (g : Fam) : Fm0 := if g = G1 S then A else B
  have fm1 : ∀ A B, fm A B (G1 S) = A := fun A B => if_pos rfl
  have fm2 : ∀ A B, fm A B (G2 S) = B := fun A B => if_neg hG.symm
  refine r1_val (κV := 1382 / 1024) (κO := 1536 / 1024) (e2 := S.e2 / 65536) (e1 := S.e1 / 65536) (kb := 3994 / 1024) (kh := 1229 / 1024) (VX := D.VX) (VO := D.VO) (Y := D.Y) (E2 := E2 S)
    (KO := L.KO) (KV := L.KV) (K0 := L.K0) (T := L.T) (T8 := fun _ => L.T8) (J := L.J) (S := L.S) (S8 := fun _ => L.S8) (w := D.w) (w8 := fun _ => D.w8) (KFH := pk L.B0 L.B1) (KFD := pk L.F0 L.F1) (KH := L.KH) (KD := L.KD)
    (f0 := ⟨D.V0, 3431 / 1024, 1233 / 1024, 1058 / 1024⟩) (fh := fm ⟨D.V1, 4, 1256 / 1024, 1102 / 1024⟩ ⟨D.V2, 4, 1353 / 1024, 1073 / 1024⟩) (fd := fm ⟨D.V3, 4, 1179 / 1024, 1102 / 1024⟩ ⟨D.V4, 4, 1213 / 1024, 1073 / 1024⟩)
    hI i2 N.cV (fun p t => (inv.mV p t).trans (N.rV _ _ _ (st_le hI p t))) N.cO (fun p t => (inv.mO p t).trans (N.rO _ _ _ (st_le hI p t)))
    (fun x y _ => by unfold E2; positivity) (nn _) (nn _) (fun p t t' h h' => ?_) N.yb N.yh (fun p t t' h => ?_)
    (fun Z _ _ M l x c => hL.kO Z M l x (c.trans hq)) (fun Z _ _ M l x c => hL.kV Z M l x (c.trans hq)) (fun Z _ _ M l m x z a b c => hL.t Z M l m x z a b (c.trans hq)) ?_
    (fun Z _ _ M M' l x d c => hL.j Z M M' l x d (c.trans hq)) (fun Z _ _ M l m x z a b c => hL.s Z M l m x z a b (c.trans hq)) ?_ N.w (fun _ _ => N.w8) (kw_le hq (nn _) zero_le_one ?_ le_rfl hL.k0) ?_ ?_
    (fun Z _ _ M l m x a b c => hL.kH Z M l m x a b (c.trans hq)) (fun Z _ _ M l m x a b c => hL.kD Z M l m x a b (c.trans hq)) N.ok N.pH N.pD N.dO N.dV N.dU ?_ ?_ ?_ ?_ ?_
  · refine (inv.m2 p t t' h h').trans (le_of_eq ?_); unfold m2E E2; norm_num
  · refine (inv.dY p t t' h).trans ?_
    exact mul_le_mul (N.rY _ _ _ (st_le hI p t)) (N.rY _ _ _ (st_le hI p t')) (tabN_nn _ _ _ _ _) ((tabN_nn _ _ _ _ _).trans (N.rY _ _ _ (st_le hI p t)))
  · exact both (fun Z _ _ M l x z c => hL.t8 _ (by rw [g1o]; exact nn _) (by rw [g1o]; linarith) Z M l x z (c.trans hq)) fun Z _ _ M l x z c => hL.t8 _ (by rw [g2o]; exact nn _) (by rw [g2o]; linarith) Z M l x z (c.trans hq)
  · exact both (fun Z _ _ M l x z c => hL.s8 _ (by rw [g1o]; exact nn _) (by rw [g1o]; linarith) Z M l x z (c.trans hq)) fun Z _ _ M l x z c => hL.s8 _ (by rw [g2o]; exact nn _) (by rw [g2o]; linarith) Z M l x z (c.trans hq)
  · linarith
  · refine both ?_ ?_
    · rw [pk1, g1b, g1o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.b0
    · rw [pk2, g2b, g2o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.b1
  · refine both ?_ ?_
    · rw [pk1, g1f, g1o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.f0
    · rw [pk2, g2f, g2o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.f1
  · change _ = _ :: [fm _ _ (G1 S), fm _ _ (G2 S)]; rw [fm1, fm2]; rfl
  · change _ = [fm _ _ (G1 S), fm _ _ (G2 S)]; rw [fm1, fm2]; rfl
  · exact ⟨N.v0, by dsimp only; linarith, by dsimp only; linarith⟩
  · refine both ?_ ?_
    · rw [pk1, fm1, g1b, g1f, g1o]; exact ⟨N.v1, by dsimp only; linarith, by dsimp only; linarith⟩
    · rw [pk2, fm2, g2b, g2f, g2o]; exact ⟨N.v2, by dsimp only; linarith, by dsimp only; linarith⟩
  · refine both ?_ ?_
    · rw [pk1, fm1, g1b, g1f, g1o]; exact ⟨N.v3, by dsimp only; linarith, by dsimp only; linarith⟩
    · rw [pk2, fm2, g2b, g2f, g2o]; exact ⟨N.v4, by dsimp only; linarith, by dsimp only; linarith⟩

/-- Certificate of rounds 0 and 1 for a custom `S : St`. -/
def CertL (S : St) (L : L1T) (L0 : R0T) (q go g : ℕ) (B : ℚ) : Prop :=
  ∃ D : Dt1, Num1 q S L D ∧ r0B q go g D.X L0 ≤ B

/-- **Master `B2-AMGM + B-FRAC` combination theorem**: produces `SplitLe U q a b c`! -/
theorem splitLe_of_light {U m go g q K D t0 : ℕ} [NeZero U]
    (h : Cs U m (go * 2) g) (h2 : 2 ≤ q) (hq : q ≤ 28) (hK : K ≤ 50) (hD : 0 < D) (ht : t0 ≤ 50)
    {bs : List ℕ} {a b c Bhi Blo : ℚ}
    {MB VL : List (List (List ℕ))} (hMB : At2w mB q MB)
    (hck : ckVL q K (PWS.S2 q).eO (PWS.S2 q).eV MB (PWS.S2 q).O VL = true)
    {L : L1T} (hL : L.Ok) {L0 : R0T} (hL0 : ∀ D : Dt1, L0.Ok 28 D.X)
    (hPath : PathLeFrac h (mkTab D t0 bs) q a b)
    (hLo : MBFLo (Fin q) K (go * 2) g D t0 bs Blo)
    (hHi : CertL { PWS.S2 q with V := VL } L L0 q go g Bhi)
    (hSum : Bhi + ((go * g - 1 : ℕ) : ℚ) * Blo ≤ c) :
    SplitLe U q a b c := by
  have e : 2 ≤ go ∧ 1 ≤ g := by rcases h.e with ⟨-, a1, b1, -⟩ | ⟨-, a1, b1, -⟩ | ⟨-, a1, b1, -⟩ <;> omega
  obtain ⟨Dt, hN, hB⟩ := hHi
  have hPairHi : pairSumL (I := Fin q) (go * 2) g 12 K PWL.cL ≤ Bhi :=
    (r0_bound e.1 e.2 (Fintype.card_fin q) hN.ok (r0_le hq (hL0 Dt)) (val1L_of h2 hq hK (Fintype.card_fin q) hMB hck hL hN)).trans hB
  have hPairLo := amgmLo_real h hD ht hLo
  refine hPath.to_split ?_
  refine (amgm_pair_split (K := K) h (by omega) e.2 (wt_of_tab h (mkTab D t0 bs)) (PWF.wt_bounds h hPath.1)).trans ?_
  exact (add_le_add hPairHi (mul_le_mul_of_nonneg_left hPairLo (Nat.cast_nonneg _))).trans hSum

end PWP
end

section
namespace PWK
open P512K hiding K1r K1r_eq Lcr LdG LdG.e LdG.h16 LdG.h32 LdG.h64 LdG.mk LdG.s LdG.v d1_ok dm_eq m14 num1_ok num_all out_all r0_all stM_ok
open P512S hiding APg Bd ChkL DW Fa Fa8 Fa_eq Fa_get G_eq K1OK K2OKm KDOK KSOK LLg LSg LW LW_ex LawOK LawOK.mono LawOK.take Loc Loc.kt Loc.l2 Loc.lD Loc.lJ Loc.lS Loc.lT Loc.mk Loc.mt Loc.sq OO OO_sum PL PNok RCS_eq ScOK T3 TJOK TLg TSOK TSlit TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le TpM UU W4 W4_open W4p WL WL_eq Wd ZT b16_nn base_ok cC cM card_wd cks_spec cksq_spec cm count count2 countQ countT countW cov0 cov0T covZ cov_tau cross cross1 d0_step dL dig dig_le expand fG fixA fixR frZ frZ_le_one frZ_le_tw frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep full_lt gG gJ gT gT_eq gU gU_dep gU_le gU_nonneg gU_sum get_mem gl_sum gps_sum gpt_wd gr gt21 gt_eq instNonemptyWd instTape instTpM inv_r inv_step k1_of_kd k1_sum k2C k2C_spec k2_ok kap kdC_spec kd_ok ksC_spec ks_ok law8 lawC_spec law_ok leaf2 load m1R_sound m1_step m1_val m2R_sound m2_step mR_sound m_step m_step_whole midV midV_eq midX midX_eq mom mom_split mom_succ mq_eq mrg_nn nG nG_eq nu_gpt okS okS_lv one oq_eq ot_eq own2 ownRound ownRound_self ownT own_cls own_fac own_leaf own_sum pairRound pairSum pairSum_paths pair_load pb_eq pbn pk pk_eq pk_slot pr pr2M pr2M_dep pr2M_eq pr2M_nonneg pr2_K2 pr2_TS pr_K1 pr_KD pr_KS pr_TJ pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg pv roots_le round_law rounds_ok rt run_sound sH sT_le same same1 sbs_eq scQ scQ_ok scr sl7 sliceR_sound sp_eq stD stF stM step_ok stp sum_ind tS_eq tau tau_cap tau_le tjC_spec tj_le tj_ok tow_eq tsA_spec tsQ tsQ_ok ts_ok tw tw_mob tw_sum two_moments ug_eq w2 wd wgt wt_eq zD zD_eq zK zK_eq zN zN_eq zT zT_eq zTs zTs_eq zd zd_eq zpD_eq zp_eq
open PWS
open Finset
open P512P hiding Dt1.m Num1 Num1.cG Num1.cO Num1.cV Num1.cW Num1.dO Num1.dU Num1.dV Num1.mk Num1.ok Num1.pD Num1.pH Num1.rG Num1.rO Num1.rV Num1.rW Num1.rY Num1.u1 Num1.u2 Num1.v0 Num1.v1 Num1.v2 Num1.v3 Num1.v4 Num1.w Num1.w8 Num1.yG Num1.yW Num1.yb Num1.yh
open PWP
open P512V hiding LcOk LcOk.j LcOk.k1 LcOk.kD LcOk.kH LcOk.kO LcOk.kV LcOk.mk LcOk.s LcOk.s8 LcOk.t LcOk.t8 ckS_ok lc_ok
open PWV
open ShrincsGolfCandidate.CodeW
open P512G hiding an_eq ch cond_ble cut e8 ev g2 pk pwL sI uP uT
open PWG
set_option exponentiation.threshold 100000

/-- Single-route kernel check bundle (`go = 8, g = 1` or `go = 16, g = 1` or `go = 16, g = 2`) on custom `S : St`. -/
structure LdG1 (q go g : ℕ) (S : St) (Lgr : Lg0) (B : ℕ) (c : Ck) : Prop where
  s : StOk q S Lcr c
  e : bd2 (2 ^ 112) S.E = true
  v : ckV q S (La q) = true
  hrun : run2 q go S (La q) c.o [(g, Lgr, B)] = true

theorem certL_of_ldG1 {q go g B : ℕ} {S : St} {Lgr : Lg0} {c : Ck}
    (hq : q ≤ 28) (hgo : go = 8 ∨ go = 16)
    (hLgr : (g = 1 ∧ Lgr = Lgr1) ∨ (g = 2 ∧ Lgr = Lgr2))
    (h : LdG1 q go g S Lgr B c) :
    PWP.CertL S Lr P512G.L0 q go g ((B : ℚ) / 2 ^ 320) := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := Vi_num hq S
  obtain ⟨s1, s2⟩ := ck12 h.v
  have hN : Num1 q S Lr (mkD S c (Vi q S)) := num1_ok hq lc_ok h.s s1 s2 (fm_all hq h.v) v0 v1 v2 v3 v4
  have hO : P512Z.OuOK q S (La q) c.o (mkD S c (Vi q S)) := {
    MO := fun _ _ _ _ => le_rfl
    MT := fun _ _ _ _ => le_rfl
    U := fun _ _ _ _ _ => le_rfl
    V0 := z_V0 rfl, V1 := z_V1 rfl, V2 := z_V2 rfl, V3 := z_V3 rfl, V4 := z_V4 rfl
    PH := rfl, PD := rfl
    bE := h.e, b1 := h.s.t.e1, b2 := h.s.t.e2
    bH := bd3_up (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (stP_b h.s.H)
    bD := stP_b h.s.D
  }
  have l := z_la q (mkD S c (Vi q S))
  rcases hLgr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have g1 := z_lg1 (mkD S c (Vi q S)); rw [← La_J q] at g1
    exact ⟨mkD S c (Vi q S), hN, P512Z.run2_ok hq hgo h.hrun l hO (1, Lgr1, B) (List.mem_singleton.mpr rfl) le_rfl g1⟩
  · have g2 := z_lg2 (mkD S c (Vi q S)); rw [← La_J q] at g2
    exact ⟨mkD S c (Vi q S), hN, P512Z.run2_ok hq hgo h.hrun l hO (2, Lgr2, B) (List.mem_singleton.mpr rfl) one_le_two g2⟩

end PWK
end
