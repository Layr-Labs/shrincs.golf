import ShrincsGolfCandidate.Match.CodeWTR
import ShrincsGolfCandidate.Match.CodeWSM
import ShrincsGolfCandidate.Match.CodeWSplitCS
import ShrincsGolfCandidate.Match.CodeWO13Prop
import ShrincsGolfCandidate.Match.CodeWPathFracAll
/-!
# Three-way split (`S_mod` + `CS_sE_beta0` + `O13_min3`) bridge to `SplitLe` (`CodeWSplitThy.lean`)

Zero edits to `CodeWBase`, `CodeWTP`, `CodeWTQ`, `CodeWTR`, `CodeWS2`, `CodeWP*`, `CodeWQ*`.
Partitions all distinct path pairs `(p, p')` (`p' ≠ p`) into three disjoint classes:
1. `same2 h 12 p p'` (same Round-2 owner and all 12 middle leaves, different same-parity Round-0 owner):
   bounded by `PWCS.same2Pair_bound` (`≤ cs1B k q / 2^320`).
2. `same13 h p p'` (same Round-0/1 owner and leaves and first 11 middle leaves, different Round-13 leaf):
   bounded by `PWO13_Thy.o13Start_bound` (`≤ o13B k q / 2^320`).
3. Remaining distinct pairs: bounded by `pairSumMod` (`S_mod q`) via `PWSM.certM_all` + `PWS.mid2_no13_all`
   (`≤ smodB k q / 2^320`).
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000
set_option Elab.async false
set_option linter.all false

/-! ### Part 1: Modified pair sum `pairSumMod` (`S_mod`) in `PWS` -/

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

/-- Two `(k + 1)`-step middle paths share their first `k` leaves (i.e. agree on rounds `2 .. 2+k-1`). -/
def sameInit : (k : ℕ) → PtM (k + 1) → PtM (k + 1) → Prop
  | 0, _, _ => True
  | k + 1, s, s' => s.1 = s'.1 ∧ sameInit k s.2 s'.2

theorem sameInit_refl : ∀ k (s : PtM (k + 1)), sameInit k s s
  | 0, _ => trivial
  | k + 1, s => ⟨rfl, sameInit_refl k s.2⟩

theorem sameInit_symm : ∀ k {s s' : PtM (k + 1)}, sameInit k s s' → sameInit k s' s
  | 0, _, _, _ => trivial
  | k + 1, _, _, h => ⟨h.1.symm, sameInit_symm k h.2⟩

/-- Same-owner middle-round pair value dropping the last middle round (`k = 1` gives `0`). -/
noncomputable def midX_no13 {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (cL : (I → Owner) → Owner → Λ → ℚ) : ℕ → (I → Owner) → Owner → ℚ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | k + 2, p, t => PWS.ownRound (midV cL (k + 1)) (midX_no13 cL (k + 1)) p t

theorem midX_no13_eq_valO_no13 {I : Type} [Fintype I] [DecidableEq I] :
    ∀ k, midX_no13 (I := I) PWL.cL k = valO_no13 (I := I) PWL.lastP k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      funext p t
      unfold midX_no13 valO_no13
      rw [PWL.mid_valP (k + 1), midX_no13_eq_valO_no13 (k + 1)]

theorem midX_no13_eq {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (cL : (I → Owner) → Owner → Λ → ℚ) :
    ∀ (k : ℕ) (p : I → Owner) (t : Owner),
      midX_no13 cL (k + 1) p t =
        umean (TpM I Λ (k + 1)) fun h => umean (PtM (k + 1)) fun s => ∑ s' : PtM (k + 1),
          if sameInit k s s' then 0 else cM cL (k + 1) p t s h * cM cL (k + 1) p t s' h
  | 0, p, t => by
      unfold midX_no13 sameInit umean; simp
  | k + 1, p, t => by
      change PWS.ownRound (midV cL (k + 1)) (midX_no13 cL (k + 1)) p t = _
      unfold PWS.ownRound
      rw [umean_prod]
      refine umean_congr fun r => ?_
      rw [umean_prod]
      refine umean_congr fun v => ?_
      have sw := swapAll (A := Leaf) (S := PtM (k + 1)) (Ω := TpM I Λ (k + 1)) fun l m s s' hM =>
        if l = m ∧ sameInit k s s' then 0
        else (frc p t l r v * cM cL (k + 1) (fun i => shift (p i) (r i)) (shift t l) s hM) *
          (frc p t m r v * cM cL (k + 1) (fun i => shift (p i) (r i)) (shift t m) s' hM)
      refine Eq.trans ?_ (sw.trans (umean_congr fun _ => umean_congr fun _ => sum_congr rfl fun _ _ => ?_))
      · refine umean_congr fun l => sum_congr rfl fun m _ => ?_
        by_cases hml : m = l
        · subst hml
          rw [if_pos rfl, midX_no13_eq cL k, ← umean_mul_left]
          refine umean_congr fun hM => ?_
          rw [← umean_mul_left]
          refine umean_congr fun s => ?_
          rw [mul_sum]
          refine sum_congr rfl fun s' _ => ?_
          simp only [true_and]; split_ifs <;> ring
        · rw [if_neg hml, midV_eq, pairF, ← umean_mul_left]
          refine umean_congr fun hM => ?_
          rw [← umean_mul_left]
          refine umean_congr fun s => ?_
          rw [mul_sum]
          refine sum_congr rfl fun s' _ => ?_
          have hlm : ¬ (l = m) := Ne.symm hml
          simp only [hlm, false_and, if_false]; ring
      · simp only [sameInit, cM, P512S.ext]
        split_ifs <;> simp [*]

/-- Round-2 value dropping same-path diagonal (`t = t'`, `s' = s`). -/
noncomputable def phiMod {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (cL : (I → Owner) → Owner → Λ → ℚ) (k : ℕ) (p : I → Owner) (t t' : Owner) : ℚ :=
  if t = t' then midX cL k p t else midV cL k p t t'

/-- Modified pair sum of one load (matches `S_mod q`). -/
noncomputable def pairSumMod {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (n g k : ℕ) (cL : (I → Owner) → Owner → Λ → ℚ) : ℚ :=
  pairRound0 (n := n) g (pairRound1 (phiMod cL k)) (ownRound1 (phiMod cL k) (midX_no13 cL k))

/-- Two model paths share the exact same round-2 owner and middle path. -/
def same2M {n g k : ℕ} (t t' : Pth0 n g k) : Prop :=
  nx1 (nx0 t.1 t.2.1) t.2.2.1 = nx1 (nx0 t'.1 t'.2.1) t'.2.2.1 ∧ t.2.2.2 = t'.2.2.2

/-- Two model paths share the exact same `(owner0, l0, l1)` and first `k` middle leaves. -/
def same13M {n g k : ℕ} (t t' : Pth0 n g (k + 1)) : Prop :=
  t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ t.2.2.1 = t'.2.2.1 ∧ sameInit k t.2.2.2 t'.2.2.2

theorem pairSumMod_paths {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ] {n g : ℕ}
    (k : ℕ) (cL : (I → Owner) → Owner → Λ → ℚ) :
    pairSumMod (I := I) n g (k + 1) cL =
      umean (I → Own0 n g) fun p => umean (I → L16) fun r => umean (I → Wd0) fun v =>
      umean ((I → L16) × (I → Wd1) × TpM I Λ (k + 1)) fun h =>
      umean (Pth0 n g (k + 1)) fun t => ∑ t',
        if t' = t ∨ same2M t t' ∨ same13M t t' then 0 else cov0 cL p r v h t * cov0 cL p r v h t' := by
  have eV : ∀ (p : I → Own1 n) (t t' : Own1 n),
      pairRound1 (phiMod cL (k + 1)) p t t' =
        umean ((I → L16) × (I → Wd1) × TpM I Λ (k + 1)) fun h =>
        umean (L16 × PtM (k + 1)) fun s => ∑ s' : L16 × PtM (k + 1),
          if nx1 t s.1 = nx1 t' s'.1 ∧ s'.2 = s.2
          then 0 else ext frc1 nx1 (cM cL (k + 1)) p t s h * ext frc1 nx1 (cM cL (k + 1)) p t' s' h := fun p t t' => by
    unfold pairRound1
    rw [umean_prod]
    refine umean_congr fun r1 => ?_
    rw [umean_prod]
    refine umean_congr fun v1 => ?_
    have sw1 := swapAll (A := L16) (S := PtM (k + 1)) (Ω := TpM I Λ (k + 1)) fun l m s s' hM =>
      if nx1 t l = nx1 t' m ∧ s' = s
      then 0
      else (frc1 p t l r1 v1 * cM cL (k + 1) (fun i => nx1 (p i) (r1 i)) (nx1 t l) s hM) *
        (frc1 p t' m r1 v1 * cM cL (k + 1) (fun i => nx1 (p i) (r1 i)) (nx1 t' m) s' hM)
    refine Eq.trans ?_ sw1
    refine umean_congr fun l => sum_congr rfl fun m _ => ?_
    by_cases hnx : nx1 t l = nx1 t' m
    · unfold phiMod; rw [if_pos hnx, hnx, midX_eq, ownF, ← umean_mul_left]
      refine umean_congr fun hM => ?_
      rw [← umean_mul_left]
      refine umean_congr fun s => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      simp only [true_and]; split_ifs <;> ring
    · unfold phiMod; rw [if_neg hnx, midV_eq, pairF, ← umean_mul_left]
      refine umean_congr fun hM => ?_
      rw [← umean_mul_left]
      refine umean_congr fun s => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      simp only [hnx, false_and, if_false]; ring
  have eX : ∀ (p : I → Own1 n) (t : Own1 n),
      ownRound1 (phiMod cL (k + 1)) (midX_no13 cL (k + 1)) p t =
        umean ((I → L16) × (I → Wd1) × TpM I Λ (k + 1)) fun h =>
        umean (L16 × PtM (k + 1)) fun s => ∑ s' : L16 × PtM (k + 1),
          if s'.1 = s.1 ∧ sameInit k s.2 s'.2
          then 0 else ext frc1 nx1 (cM cL (k + 1)) p t s h * ext frc1 nx1 (cM cL (k + 1)) p t s' h := fun p t => by
    unfold ownRound1
    rw [umean_prod]
    refine umean_congr fun r1 => ?_
    rw [umean_prod]
    refine umean_congr fun v1 => ?_
    have sw1 := swapAll (A := L16) (S := PtM (k + 1)) (Ω := TpM I Λ (k + 1)) fun l m s s' hM =>
      if m = l ∧ sameInit k s s' then 0
      else (frc1 p t l r1 v1 * cM cL (k + 1) (fun i => nx1 (p i) (r1 i)) (nx1 t l) s hM) *
        (frc1 p t m r1 v1 * cM cL (k + 1) (fun i => nx1 (p i) (r1 i)) (nx1 t m) s' hM)
    refine Eq.trans ?_ sw1
    refine umean_congr fun l => sum_congr rfl fun m _ => ?_
    have hnx : nx1 t l = nx1 t m ↔ m = l := by rw [nx_eq]; simp [eq_comm]
    by_cases hml : m = l
    · subst hml
      beta_reduce
      rw [if_pos rfl, midX_no13_eq cL k, ← umean_mul_left]
      refine umean_congr fun hM => ?_
      rw [← umean_mul_left]
      refine umean_congr fun s => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      simp only [true_and]; split_ifs <;> ring
    · beta_reduce
      rw [if_neg (show ¬ nx1 t l = nx1 t m by rwa [hnx])]
      unfold phiMod; rw [if_neg (show ¬ nx1 t l = nx1 t m by rwa [hnx]), midV_eq, pairF, ← umean_mul_left]
      refine umean_congr fun hM => ?_
      rw [← umean_mul_left]
      refine umean_congr fun s => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      simp only [hml, false_and, if_false]; ring
  unfold pairSumMod pairRound0
  refine umean_congr fun p => umean_congr fun r => umean_congr fun v => ?_
  have sw := swapAll (A := Own0 n g × L16) (S := L16 × PtM (k + 1))
    (Ω := (I → L16) × (I → Wd1) × TpM I Λ (k + 1)) fun z z' s s' h =>
    if (z', s') = (z, s) ∨
        (nx1 (nx0 z.1 z.2) s.1 = nx1 (nx0 z'.1 z'.2) s'.1 ∧ s.2 = s'.2) ∨
        (z.1 = z'.1 ∧ z.2 = z'.2 ∧ s.1 = s'.1 ∧ sameInit k s.2 s'.2) then 0
    else frc0 p z.1 z.2 r v * ext frc1 nx1 (cM cL (k + 1)) (fun i => nx0 (p i) (r i)) (nx0 z.1 z.2) s h *
      (frc0 p z'.1 z'.2 r v * ext frc1 nx1 (cM cL (k + 1)) (fun i => nx0 (p i) (r i)) (nx0 z'.1 z'.2) s' h)
  refine Eq.trans ?_ (sw.trans (umean_congr fun h => ?_))
  · refine Eq.trans ?_ (umean_prod _).symm
    refine umean_congr fun t => umean_congr fun l => ?_
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine sum_congr rfl fun t' _ => sum_congr rfl fun m _ => ?_
    by_cases e : t' = t ∧ m = l
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos ⟨rfl, rfl⟩, eX, ← umean_mul_left]
      refine umean_congr fun h => ?_
      rw [← umean_mul_left]
      refine umean_congr fun s => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      have heq : (s'.1 = s.1 ∧ sameInit k s.2 s'.2) ↔
          (((t', m), s') = ((t', m), s) ∨
            (nx1 (nx0 t' m) s.1 = nx1 (nx0 t' m) s'.1 ∧ s.2 = s'.2) ∨
            (t' = t' ∧ m = m ∧ s.1 = s'.1 ∧ sameInit k s.2 s'.2)) := by
        constructor
        · rintro ⟨a, b⟩; exact Or.inr (Or.inr ⟨rfl, rfl, a.symm, b⟩)
        · rintro (h1 | ⟨h1, h2⟩ | ⟨_, _, h1, h2⟩)
          · simp only [Prod.mk.injEq, true_and] at h1; rw [h1]; exact ⟨rfl, sameInit_refl k s.2⟩
          · rw [nx_eq] at h1; rw [h2]; exact ⟨h1.2.symm, sameInit_refl k s'.2⟩
          · exact ⟨h1.symm, h2⟩
      rw [if_congr heq rfl rfl]; split_ifs <;> ring
    · rw [if_neg e, eV, ← umean_mul_left]
      refine umean_congr fun h => ?_
      rw [← umean_mul_left]
      refine umean_congr fun s => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s' _ => ?_
      have heq : (nx1 (nx0 t l) s.1 = nx1 (nx0 t' m) s'.1 ∧ s'.2 = s.2) ↔
          (((t', m), s') = ((t, l), s) ∨
            (nx1 (nx0 t l) s.1 = nx1 (nx0 t' m) s'.1 ∧ s.2 = s'.2) ∨
            (t = t' ∧ l = m ∧ s.1 = s'.1 ∧ sameInit k s.2 s'.2)) := by
        constructor
        · rintro ⟨a, b⟩; exact Or.inr (Or.inl ⟨a, b.symm⟩)
        · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2, _, _⟩)
          · exfalso; simp only [Prod.mk.injEq] at h1; exact e h1.1
          · exact ⟨h1, h2.symm⟩
          · exfalso; exact e ⟨h1.symm, h2.symm⟩
      rw [if_congr heq rfl rfl]; split_ifs <;> ring
  · rw [← umean_equiv (Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM (k + 1)))]
    refine umean_congr fun z => ?_
    rw [← Equiv.sum_comp (Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM (k + 1)))]
    refine sum_congr rfl fun z' _ => ?_
    simp only [(Equiv.prodAssoc (Own0 n g) L16 (L16 × PtM (k + 1))).injective.eq_iff]
    refine if_congr (or_congr (by simp only [Prod.mk.eta]) (or_congr ?_ ?_)) rfl rfl
    · unfold same2M; rfl
    · unfold same13M; rfl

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

/-! ### Part 2: Bridge `S_mod`, `CS_sE_beta0`, and `O13_min3` to `SplitLe` (`PWP`) -/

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
open PWF (Cs pT tp tpP dw de dat um_dat um_fp um_bij lf16 lf8 wd0 wd1 wd2 scH mkTab wt_of_tab PathLeFrac)
open P512E (Om0 Om1 dg0 dg1 ls scE nxO cm oM shr fr4 ow0' oM_eq)
open PWE (S0 S1 X0 X1 X2)

/-- Two real paths share the same round-2 owner and middle-round path. -/
def same2 {U m ng g : ℕ} [NeZero U] (h : Cs U m ng g) (k : ℕ) (p p' : Pth U) : Prop :=
  same2M (mP h k p) (mP h k p')

/-- Two real paths share `(owner0, l0, l1)` and the first `k` middle leaves. -/
def same13 {U m ng g : ℕ} [NeZero U] (h : Cs U m ng g) (k : ℕ) (p p' : Pth U) : Prop :=
  same13M (mP h (k + 1) p) (mP h (k + 1) p')

theorem ptM_eq_tpP (c : Choice) : ∀ k r, PWS.toP k (ptM k r c) = tpP k r c
  | 0, _ => rfl
  | k + 1, r => congrArg (lf8 c r, ·) (ptM_eq_tpP c k (r + 1))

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

/-! #### 2A: `S_mod` (`pairSumMod`) real bridge and Round-0/1 bound -/

theorem pairMod_real {I : Type} [Fintype I] [DecidableEq I] {U m ng g : ℕ} [NeZero U]
    (h : Cs U m ng g) {k : ℕ} (hk : 2 + (k + 1) = 14) :
    umean (I → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p ∨ same2 h (k + 1) p p' ∨ same13 h k p p' then 0
      else pathCov U (Set.range H) p * pathCov U (Set.range H) p') =
    pairSumMod (I := I) ng g (k + 1) PWL.cL := by
  rw [pairSumMod_paths]
  let G : (I → Own0 ng g) → (I → L16) → (I → Wd0) → (I → L16) × (I → Wd1) × TpM I (I → PWL.SigL) (k + 1) → ℚ := fun p r v x =>
    umean (Pth0 ng g (k + 1)) fun t => ∑ t',
      if t' = t ∨ same2M t t' ∨ same13M t t' then 0 else cov0 PWL.cL p r v x t * cov0 PWL.cL p r v x t'
  let F : (I → PWF.Dt ng g (k + 1)) → ℚ := fun D => G (fun i => ((D i).1, (D i).2.2.1.1)) (fun i => (D i).2.1) (fun i => (D i).2.2.1.2)
    (fun i => (D i).2.2.2.1.1.1, fun i => (D i).2.2.2.1.1.2, rdT (k + 1) (fun i => (D i).2.2.2.1.2) fun i => (D i).2.2.2.2)
  have b := mP_bij h hk
  have e : ∀ H : I → Choice, (umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p ∨ same2 h (k + 1) p p' ∨ same13 h k p p' then 0
      else pathCov U (Set.range H) p * pathCov U (Set.range H) p') =
      F fun i => dat h (k + 1) (H i) := fun H => by
    change _ = G (fun i => ow0 h (H i)) (fun i => lf16 (H i) 0) (fun i => wd0 (H i))
      (fun i => lf16 (H i) 1, fun i => wd1 (H i), rdT (k + 1) (fun i => tp (k + 1) 2 (H i)) fun i => PWL.lst (H i))
    rw [rdT_tp]
    refine Eq.trans ?_ (um_bij b _).symm
    refine umean_congr fun p => ?_
    rw [← (Equiv.ofBijective _ b).sum_comp]
    refine sum_congr rfl fun p' _ => ?_
    simp only [Equiv.ofBijective_apply, b.1.eq_iff, cov_real h hk]; rfl
  rw [umean_congr e, um_dat h hk F]
  have s1 : ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℚ),
      (umean A fun a => umean B fun b => umean C fun c => f a b c) = umean B fun b => umean A fun a => umean C fun c => f a b c :=
    fun A B C _ _ _ f => umean_comm _
  have e3 : ∀ (w : I → Fin ng) (r : I → L16) (z : I → Fin g × Wd0),
      (umean (PWE.Th1 I (k + 1)) fun θ => umean (I → PWL.SigL) fun s => F fun i => (w i, r i, z i, (θ.1 i, θ.2 i), s i)) =
      umean ((I → L16) × (I → Wd1) × TpM I (I → PWL.SigL) (k + 1)) (G (fun i => (w i, (z i).1)) r fun i => (z i).2) := fun w r z => by
    rw [umean_prod, um_fp, umean_prod]
    refine umean_congr fun a => ?_
    rw [umean_prod]
    exact umean_congr fun c => um_rdT (k + 1) fun x => G (fun i => (w i, (z i).1)) r (fun i => (z i).2) (a, c, x)
  refine (umean_congr fun w => umean_congr fun r => umean_congr fun z => e3 w r z).trans ?_
  rw [um_fp]
  refine umean_congr fun w => ?_
  refine Eq.trans (umean_congr fun r => um_fp _) ?_
  exact s1 _ _ _ _

theorem invMod_of {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} (h13 : 13 ≤ q) (hq : q ≤ 28)
    (hI : Fintype.card I = q) :
    InvP q PDW.KT (PWS.S_mod q) (I := I) (phiMod PWL.cL 12) (midX_no13 PWL.cL 12) := by
  have inv : InvP q PDW.KT (PWS.S2 q) (I := I) (midV PWL.cL 12) (midX PWL.cL 12) :=
    @PWL.mid2_iff I _ _ q (PWS.S2 q) (mid2_all (by omega) hq) hI
  have hO := PWS.mid2_no13_all h13 hq I hI
  rw [← midX_no13_eq_valO_no13 12] at hO
  have hne : ∀ (p : I → Owner) (t t' : Owner), t ≠ t' →
      phiMod PWL.cL 12 p t t' = midV PWL.cL 12 p t t' := fun p t t' h => if_neg h
  refine ⟨?_, ?_, ?_, ?_, hO, ?_, ?_⟩
  · intro p t t' h; rw [hne p t t' (fun e => h (by rw [e]))]; exact inv.dM p t t' h
  · intro p t t' h; rw [hne p t t' (fun e => h (by rw [e]))]; exact inv.dG p t t' h
  · intro p t t' h; rw [hne p t t' (fun e => h (by rw [e]))]; exact inv.dY p t t' h
  · intro p t; unfold phiMod; rw [if_pos rfl]; exact inv.mO p t
  · intro p t t' h1 h2'; rw [hne p t t' h2']; exact inv.m2 p t t' h1 h2'
  · intro p t t' h1 h2'; rw [hne p t t' (fun e => h2' (by rw [e]))]; exact inv.m1 p t t' h1 h2'

theorem val1Mod_of {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
    (h13 : 13 ≤ q) (hq : q ≤ 28) (hI : Fintype.card I = q)
    {L : L1T} (hL : L.Ok) {D : Dt1} (N : Num1 q (PWS.S_mod q) L D) :
    Val1 (I := I) (n := n) q D.X (pairRound1 (phiMod PWL.cL 12)) (ownRound1 (phiMod PWL.cL 12) (midX_no13 PWL.cL 12)) := by
  have : DecidableEq Fam := Classical.decEq _
  obtain ⟨wo, d1, d2⟩ := wt_all (by omega : 2 ≤ q) hq
  have inv := invMod_of h13 hq hI
  have wo' : WtOk (PWS.S_mod q) := ⟨wo.e2, wo.e1, wo.b1, wo.f1, wo.o1, wo.b2, wo.f2, wo.o2, wo.p⟩
  have d1' : Dif (PWS.S_mod q).f1 (PWS.S_mod q).f2 (PWS.S_mod q).g1 (PWS.S_mod q).g2 := d1
  have d2' : Dif (PWS.S_mod q).n1 (PWS.S_mod q).n2 (PWS.S_mod q).h1 (PWS.S_mod q).h2 := d2
  revert N wo' d1' d2' inv
  generalize (PWS.S_mod q : St) = S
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

theorem pairSumMod_le {q k : ℕ} (h13 : 13 ≤ q) (hq : q ≤ 28) (hk : k < 2) :
    pairSumMod (I := Fin q) ((if k = 0 then 8 else 16) * 2) 1 12 PWL.cL ≤ (PWSM.smodB k q : ℚ) / 2 ^ 320 := by
  obtain ⟨Dt, hN, h16, h32⟩ := PWSM.certM_all h13 hq
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp only [↓reduceIte]
    exact (r0_bound (go := 8) (g := 1) (by omega) le_rfl (Fintype.card_fin q) hN.ok
      (r0_le hq (P512V.L0_all Dt)) (val1Mod_of h13 hq (Fintype.card_fin q) P512V.Lr_ok hN)).trans h16
  · simp only [show ¬ (1 : ℕ) = 0 by omega, ↓reduceIte]
    exact (r0_bound (go := 16) (g := 1) (by omega) le_rfl (Fintype.card_fin q) hN.ok
      (r0_le hq (P512V.L0_all Dt)) (val1Mod_of h13 hq (Fintype.card_fin q) P512V.Lr_ok hN)).trans h32

/-! #### 2B: `same2` CS bridge (`PWCS.same2Pair_bound`) -/

private theorem wt_eq_cs_wQ {U m ng : ℕ} [NeZero U] (h : Cs U m ng 1) (k : ℕ)
    {q : ℕ} (H : Fin q → Choice) (p : Pth U) :
    wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p = PWCS.wQ k (scH h 12 H p) := by
  rw [PWCS.wQ, PWCS.wN_clamp]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, wt_of_tab, PWF.w0, mkTab, PWF.scFin, PWCS.wN, PWE.D_FRAC]
    rfl
  · simp only [hk, ↓reduceIte, wt_of_tab, PWF.w1, mkTab, PWF.scFin, PWCS.wN, PWE.D_FRAC]
    rfl

private theorem wt_eq_o13_wQ {U m ng : ℕ} [NeZero U] (h : Cs U m ng 1) (k : ℕ)
    {q : ℕ} (H : Fin q → Choice) (p : Pth U) :
    wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p = PWO13.wQ k (min (scH h 12 H p) 50) := by
  rw [wt_eq_cs_wQ, PWCS.wQ, PWCS.wN_clamp]; rfl

private theorem shr_g1_eq {I : Type} [Fintype I] [DecidableEq I] {ng : ℕ} (hng : ng ≤ 32)
    (w : I → Fin ng) (tw : Fin ng) (l0 : L16) (r : I → L16) (v0 : I → Om0) (z : I → Fin 1) (te : Fin 1) :
    shr dg0 (fun i => ow0' (w i) (z i)) (ow0' tw te) l0 r v0 =
      fr4 dg0 univ l0 (fun i : ↥(cm 32 (fun i => (w i).val) tw.val) => r i.val) (fun i => v0 i.val.val) ∧
    (oM (fun i => ow0' (w i) (z i)) (ow0' tw te)).card = (cm 32 (fun i => (w i).val) tw.val).card := by
  obtain ⟨ha, hb⟩ := oM_eq hng w tw te z rfl dg0 l0 r v0
  rw [ha, hb]
  refine ⟨?_, ?_⟩
  · have hM : (univ.filter fun i : ↥(cm 32 (fun i => (w i).val) tw.val) => z i.val = te) = univ := by
      ext i; simp [Subsingleton.elim (z i.val) te]
    rw [hM]
  · have hM : (univ.filter fun i : ↥(cm 32 (fun i => (w i).val) tw.val) => z i.val = te) = univ := by
      ext i; simp [Subsingleton.elim (z i.val) te]
    rw [hM, card_univ, Fintype.card_coe]

private theorem val_eq_pathVal0 {U m ng : ℕ} [NeZero U] (h : Cs U m ng 1) (hng : ng ≤ 32) (k : ℕ)
    {q : ℕ} (H : Fin q → Choice) (p : Pth U) :
    wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p * pathCov U (Set.range H) p =
      PWCS.pathVal0 k (fun i => dw h (H i)) (fun i => lf16 (H i) 0) (fun i => wd0 (H i))
        (fun i => (lf16 (H i) 1, wd1 (H i)), fun i => tp 12 2 (H i)) (fun i => PWL.lst (H i))
        (dw h (pT p)) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP 12 2 (pT p)) := by
  have hx := PWF.X0_real h (k := 12) rfl (fun _ => 1) 1 H (pT p)
  have he := fun c => PWF.end_real U c 12 2 le_rfl rfl
  have hcL : PWL.cL (fun i => PWF.endO 12 (nxO (P512E.nx (dw h (H i)).val (lf16 (H i) 0)) (lf16 (H i) 1)) (tp 12 2 (H i)))
      (PWF.endP 12 (nxO (P512E.nx (dw h (pT p)).val (lf16 (pT p) 0)) (lf16 (pT p) 1)) (tpP 12 2 (pT p)))
      (fun i => PWL.lst (H i)) = PWF.rL14 H p := by
    unfold PWF.rL14
    exact congrArg₂ (fun a b => PWL.cL a b fun i => PWL.lst (H i))
      (funext fun i => by rw [PWF.own2 h]; exact (he (H i)).1)
      (by rw [PWF.own2 h]; exact (he (pT p)).2)
  have hcov : pathCov U (Set.range H) p =
      X0 (fun _ => 1) 1 (fun i => dw h (H i)) (dw h (pT p)) (de h (pT p)) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP 12 2 (pT p))
        (fun i => lf16 (H i) 0) (fun i => (de h (H i), wd0 (H i)))
        (fun i => (lf16 (H i) 1, wd1 (H i)), fun i => tp 12 2 (H i)) *
      PWL.cL (fun i => PWF.endO 12 (nxO (P512E.nx (dw h (H i)).val (lf16 (H i) 0)) (lf16 (H i) 1)) (tp 12 2 (H i)))
        (PWF.endP 12 (nxO (P512E.nx (dw h (pT p)).val (lf16 (pT p) 0)) (lf16 (pT p) 1)) (tpP 12 2 (pT p)))
        (fun i => PWL.lst (H i)) := by
    rw [hcL, hx, pow_one, mul_one, PWF.pathCov_eq]
  rw [wt_eq_cs_wQ h k H p, hcov]
  unfold scH PWCS.pathVal0 PWCS.pathVal1 S0 X0 X1 X2
  obtain ⟨hshr, hcard⟩ := shr_g1_eq hng (fun i => dw h (H i)) (dw h (pT p)) (lf16 (pT p) 0)
    (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) (fun i => de h (H i)) (de h (pT p))
  simp only [pow_one, mul_one, hshr, hcard]
  ring

theorem cs_pair_le {U m : ℕ} [NeZero U] {k q : ℕ} (hk : k < 2) (h13 : 13 ≤ q) (hq : q ≤ 28)
    (h : Cs U m (2 * (if k = 0 then 8 else 16)) 1)
    {p p' : Pth U} (hne : p' ≠ p) (hs : same2 h 12 p p') :
    umean (Fin q → Choice) (fun H =>
      (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p * pathCov U (Set.range H) p) *
      (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p' * pathCov U (Set.range H) p')) ≤
    (PWCS.cs1B k q : ℚ) / (((if k = 0 then 8 else 16) - 1 : ℕ) * 2 ^ 320) := by
  have hng : 2 * (if k = 0 then 8 else 16) ≤ 32 := by split_ifs <;> omega
  have hm := (same2M_iff (mP h 12 p) (mP h 12 p')).mp hs
  unfold mP ow0 at hm
  dsimp only at hm
  have hpar : (dw h (pT p)).val % 2 = (dw h (pT p')).val % 2 := hm.1
  have hl0 : lf16 (pT p) 0 = lf16 (pT p') 0 := hm.2.1
  have hl1 : lf16 (pT p) 1 = lf16 (pT p') 1 := hm.2.2.1
  have hpt : ptM 12 2 (pT p) = ptM 12 2 (pT p') := hm.2.2.2
  have htp : tpP 12 2 (pT p) = tpP 12 2 (pT p') := by
    rw [← ptM_eq_tpP, ← ptM_eq_tpP, hpt]
  have htw : dw h (pT p) ≠ dw h (pT p') := fun heq => by
    have hmp : mP h 12 p = mP h 12 p' := by
      unfold mP ow0
      exact Prod.ext (Prod.ext heq (Subsingleton.elim _ _)) (Prod.ext hl0 (Prod.ext hl1 hpt))
    exact hne ((mP_bij h (k := 12) rfl).1 hmp).symm
  let F : (Fin q → PWF.Dt (2 * (if k = 0 then 8 else 16)) 1 12) → ℚ := fun D =>
    PWCS.pathVal0 k (fun i => (D i).1) (fun i => (D i).2.1) (fun i => (D i).2.2.1.2)
      (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2) (fun i => (D i).2.2.2.2)
      (dw h (pT p)) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP 12 2 (pT p)) *
    PWCS.pathVal0 k (fun i => (D i).1) (fun i => (D i).2.1) (fun i => (D i).2.2.1.2)
      (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2) (fun i => (D i).2.2.2.2)
      (dw h (pT p')) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP 12 2 (pT p))
  have heq : umean (Fin q → Choice) (fun H =>
      (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p * pathCov U (Set.range H) p) *
      (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p' * pathCov U (Set.range H) p')) =
      umean (Fin q → Choice) (fun H => F fun i => dat h 12 (H i)) :=
    umean_congr fun H => by
      rw [val_eq_pathVal0 h hng k H p, val_eq_pathVal0 h hng k H p', ← hl0, ← hl1, ← htp]; rfl
  rw [heq, um_dat h (k := 12) rfl F]
  have hconst : ∀ (w : Fin q → Fin (2 * (if k = 0 then 8 else 16))) (r : Fin q → L16),
      (umean (Fin q → Fin 1 × Om0) fun z => umean (PWE.Th1 (Fin q) 12) fun θ => umean (Fin q → PWL.SigL) fun s =>
        F fun i => (w i, r i, z i, (θ.1 i, θ.2 i), s i)) =
      umean (Fin q → Om0) fun v0 => umean (PWE.Th1 (Fin q) 12 × (Fin q → PWL.SigL)) fun x =>
        PWCS.pathVal0 k w r v0 x.1 x.2 (dw h (pT p)) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP 12 2 (pT p)) *
        PWCS.pathVal0 k w r v0 x.1 x.2 (dw h (pT p')) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP 12 2 (pT p)) := fun w r => by
    rw [um_fp]
    dsimp only [F]
    have hne1 : Nonempty (Fin q → Fin 1) := ⟨fun _ => ⟨0, by decide⟩⟩
    rw [umean_const (Fin q → Fin 1)]
    refine umean_congr fun v0 => ?_
    let G : PWE.Th1 (Fin q) 12 × (Fin q → PWL.SigL) → ℚ := fun x =>
      PWCS.pathVal0 k w r v0 x.1 x.2 (dw h (pT p)) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP 12 2 (pT p)) *
      PWCS.pathVal0 k w r v0 x.1 x.2 (dw h (pT p')) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP 12 2 (pT p))
    exact (umean_prod G).symm
  refine (umean_congr fun w => umean_congr fun r => hconst w r).le.trans ?_
  exact PWCS.same2Pair_bound h13 hq hk (Fintype.card_fin q) (dw h (pT p)) (dw h (pT p')) htw hpar
    (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP 12 2 (pT p))

theorem cs_sum_le {U m : ℕ} [NeZero U] {k q : ℕ} (hk : k < 2) (h13 : 13 ≤ q) (hq : q ≤ 28)
    (h : Cs U m (if k = 0 then 16 else 32) 1) :
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' ≠ p ∧ same2 h 12 p p' then
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p * pathCov U (Set.range H) p) *
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p' * pathCov U (Set.range H) p')
      else 0) ≤ (PWCS.cs1B k q : ℚ) / 2 ^ 320 := by
  have ne : Nonempty (Pth U) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne U)⟩, fun _ => ⟨0, by positivity⟩)⟩
  rw [umean_comm]
  refine le_trans (umean_mono (g := fun _ => (PWCS.cs1B k q : ℚ) / 2 ^ 320) fun p => ?_) (umean_const _ _).le
  rw [umean_sum]
  set S := univ.filter fun p' : Pth U => p' ≠ p ∧ same2 h 12 p p'
  have hfilt : (∑ p' : Pth U, umean (Fin q → Choice) fun H =>
      if p' ≠ p ∧ same2 h 12 p p' then
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p * pathCov U (Set.range H) p) *
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p' * pathCov U (Set.range H) p')
      else 0) =
      ∑ p' ∈ S, umean (Fin q → Choice) fun H =>
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p * pathCov U (Set.range H) p) *
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p' * pathCov U (Set.range H) p') := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun p' _ => ?_
    by_cases hp' : p' ≠ p ∧ same2 h 12 p p'
    · rw [if_pos hp']
      exact umean_congr fun _ => if_pos hp'
    · rw [if_neg hp']
      exact (umean_congr fun _ => if_neg hp').trans (umean_const _ 0)
  rw [hfilt]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · have hcard : S.card = 7 := by
      have hc := card_same2 (go := 8) (g := 1) h (k := 12) rfl (by decide) le_rfl p
      simpa [S] using hc
    have hle : ∀ p' ∈ S, umean (Fin q → Choice) (fun H =>
        (wt_of_tab h PWF.w0 H p * pathCov U (Set.range H) p) *
        (wt_of_tab h PWF.w0 H p' * pathCov U (Set.range H) p')) ≤
        (PWCS.cs1B 0 q : ℚ) / ((7 : ℕ) * 2 ^ 320) := fun p' hp' => by
      have hmem := (mem_filter.mp hp').2
      exact cs_pair_le (k := 0) (by decide) h13 hq h hmem.1 hmem.2
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    ring_nf; exact le_rfl
  · have hcard : S.card = 15 := by
      have hc := card_same2 (go := 16) (g := 1) h (k := 12) rfl (by decide) le_rfl p
      simpa [S] using hc
    have hle : ∀ p' ∈ S, umean (Fin q → Choice) (fun H =>
        (wt_of_tab h PWF.w1 H p * pathCov U (Set.range H) p) *
        (wt_of_tab h PWF.w1 H p' * pathCov U (Set.range H) p')) ≤
        (PWCS.cs1B 1 q : ℚ) / ((15 : ℕ) * 2 ^ 320) := fun p' hp' => by
      have hmem := (mem_filter.mp hp').2
      exact cs_pair_le (k := 1) (by decide) h13 hq h hmem.1 hmem.2
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    ring_nf; exact le_rfl

/-! #### 2C: `same13` `O13_min3` bridge (`PWO13_Thy.o13Start_bound`) -/

/-- Append a final leaf to an `n`-step middle path `Pth n`. -/
def joinPth : (n : ℕ) → P512S.Pth n → Leaf → P512S.Pth (n + 1)
  | 0, _, l => (l, ())
  | n + 1, π, l => (π.1, joinPth n π.2 l)

/-- Append a final leaf to an `n`-step `PtM n`. -/
def joinPtM : (n : ℕ) → PtM n → Leaf → PtM (n + 1)
  | 0, _, l => (l, ())
  | n + 1, π, l => (π.1, joinPtM n π.2 l)

/-- Peel the first `n` leaves of `PtM (n + 1)`. -/
def initPtM : (n : ℕ) → PtM (n + 1) → PtM n
  | 0, _ => ()
  | n + 1, s => (s.1, initPtM n s.2)

/-- Extract the last leaf of `PtM (n + 1)`. -/
def lastPtM : (n : ℕ) → PtM (n + 1) → Leaf
  | 0, s => s.1
  | n + 1, s => lastPtM n s.2

theorem toP_joinPtM : ∀ n (π : PtM n) (l : Leaf), PWS.toP (n + 1) (joinPtM n π l) = joinPth n (PWS.toP n π) l
  | 0, _, _ => rfl
  | n + 1, π, l => congrArg (π.1, ·) (toP_joinPtM n π.2 l)

theorem joinPtM_init_last : ∀ n (s : PtM (n + 1)), joinPtM n (initPtM n s) (lastPtM n s) = s
  | 0, (_, ()) => rfl
  | n + 1, (a, s) => congrArg (a, ·) (joinPtM_init_last n s)

theorem initPtM_joinPtM : ∀ n (π : PtM n) (l : Leaf), initPtM n (joinPtM n π l) = π
  | 0, (), _ => rfl
  | n + 1, (a, π), l => congrArg (a, ·) (initPtM_joinPtM n π l)

theorem lastPtM_joinPtM : ∀ n (π : PtM n) (l : Leaf), lastPtM n (joinPtM n π l) = l
  | 0, (), _ => rfl
  | n + 1, (_, π), l => lastPtM_joinPtM n π l

theorem sameInit_iff_initPtM : ∀ n (s s' : PtM (n + 1)), sameInit n s s' ↔ initPtM n s = initPtM n s'
  | 0, _, _ => by simp [sameInit, initPtM]
  | n + 1, s, s' => by
      simp only [sameInit, initPtM, Prod.mk.injEq, sameInit_iff_initPtM n s.2 s'.2]

/-- Equivalence `PtM (n + 1) ≃ PtM n × Leaf`. -/
def ptMSplitEquiv (n : ℕ) : PtM (n + 1) ≃ PtM n × Leaf where
  toFun s := (initPtM n s, lastPtM n s)
  invFun x := joinPtM n x.1 x.2
  left_inv := joinPtM_init_last n
  right_inv x := Prod.ext (initPtM_joinPtM n x.1 x.2) (lastPtM_joinPtM n x.1 x.2)

private theorem min_min_add (a b c : ℕ) : min (min (a + b) 50 + c) 50 = min (a + (b + c)) 50 := by omega

/-- `o13Mid` equals the explicit `(n + 1)`-round `Tape (n + 1)` expectation over `l ≠ m` at the final round. -/
theorem o13Mid_eq {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) :
    ∀ (n : ℕ) (p : I → Owner) (t : Owner) (π : P512S.Pth n) (u : ℕ),
      PWO13_Thy.o13Mid k n p t π u =
        umean (I → Tape (n + 1)) fun d => umean (I → PWL.SigL) fun sig =>
          umean Leaf fun l => ∑ m ∈ univ.erase l,
            let u1 := min (u + PWS.scr PWS.scQ P512E.ls (n + 1) p t (joinPth n π l) d) 50
            let u2 := min (u + PWS.scr PWS.scQ P512E.ls (n + 1) p t (joinPth n π m) d) 50
            (PWO13.wQ k u1 * PWS.pre (n + 1) p t (joinPth n π l) d *
              PWL.cL (fun i => PWF.endO (n + 1) (p i) (d i)) (PWF.endP (n + 1) t (joinPth n π l)) sig) *
            (PWO13.wQ k u2 * PWS.pre (n + 1) p t (joinPth n π m) d *
              PWL.cL (fun i => PWF.endO (n + 1) (p i) (d i)) (PWF.endP (n + 1) t (joinPth n π m)) sig)
  | 0, p, t, (), u => by
      unfold PWO13_Thy.o13Mid PWO13_Thy.o13Leaf
      let eT : (I → Tape 1) ≃ ((I → Leaf) × (I → Wd)) :=
        { toFun := fun d => (fun i => (d i).1.1, fun i => (d i).1.2)
          invFun := fun x i => ((x.1 i, x.2 i), ())
          left_inv := fun d => funext fun i => Prod.ext (Prod.ext rfl rfl) (Subsingleton.elim _ _)
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← umean_equiv eT.symm, umean_prod]
      refine umean_congr fun r => umean_congr fun v => umean_congr fun sig => umean_congr fun l => sum_congr rfl fun m _ => ?_
      change _ = _
      simp only [eT, Equiv.coe_fn_symm_mk, joinPth, PWS.scr, PWS.pre, PWF.endO, PWF.endP, mul_one, add_assoc]
  | n + 1, p, t, (a, π), u => by
      unfold PWO13_Thy.o13Mid
      let eT : (I → Tape (n + 2)) ≃ ((I → Leaf) × (I → Wd)) × (I → Tape (n + 1)) :=
        { toFun := fun d => ((fun i => (d i).1.1, fun i => (d i).1.2), fun i => (d i).2)
          invFun := fun x i => ((x.1.1 i, x.1.2 i), x.2 i)
          left_inv := fun d => funext fun i => Prod.ext (Prod.ext rfl rfl) rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [← umean_equiv eT.symm, umean_prod, umean_prod]
      refine umean_congr fun r => umean_congr fun v => ?_
      rw [o13Mid_eq k n, ← umean_mul_left]
      refine umean_congr fun d => ?_
      rw [← umean_mul_left]
      refine umean_congr fun sig => ?_
      rw [← umean_mul_left]
      refine umean_congr fun l => ?_
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      simp only [eT, Equiv.coe_fn_symm_mk, joinPth, PWS.scr, PWS.pre, PWF.endO, PWF.endP, min_min_add]
      ring

theorem o13Start_eq {I : Type} [Fintype I] [DecidableEq I] {ng g : ℕ} (k : ℕ)
    (tw : Fin ng) (te : Fin g) (l0 l1 : L16) (π : P512S.Pth 11) :
    PWO13_Thy.o13Start I k ng g tw te l0 l1 π =
      umean (I → Fin ng) fun w => umean (I → L16) fun r => umean (I → Fin g × Om0) fun z =>
      umean (PWE.Th1 I 12) fun θ => umean (I → PWL.SigL) fun sig =>
      umean Leaf fun l => ∑ m ∈ univ.erase l,
        let u1 := min (S0 ls scQ w tw te l0 l1 (joinPth 11 π l) r z θ) 50
        let u2 := min (S0 ls scQ w tw te l0 l1 (joinPth 11 π m) r z θ) 50
        let c1 := X0 (fun _ => 1) 1 w tw te l0 l1 (joinPth 11 π l) r z θ *
          PWL.cL (fun i => PWF.endO 12 (nxO (P512E.nx (w i).val (r i)) (θ.1 i).1) (θ.2 i))
            (PWF.endP 12 (nxO (P512E.nx tw.val l0) l1) (joinPth 11 π l)) sig
        let c2 := X0 (fun _ => 1) 1 w tw te l0 l1 (joinPth 11 π m) r z θ *
          PWL.cL (fun i => PWF.endO 12 (nxO (P512E.nx (w i).val (r i)) (θ.1 i).1) (θ.2 i))
            (PWF.endP 12 (nxO (P512E.nx tw.val l0) l1) (joinPth 11 π m)) sig
        (PWO13.wQ k u1 * c1) * (PWO13.wQ k u2 * c2) := by
  unfold PWO13_Thy.o13Start PWO13_Thy.o13R0 PWO13_Thy.o13R1
  refine umean_congr fun w => umean_congr fun r => umean_congr fun z => ?_
  rw [umean_prod, um_fp, ← umean_mul_left]
  refine umean_congr fun r1 => ?_
  rw [← umean_mul_left]
  refine umean_congr fun v1 => ?_
  rw [o13Mid_eq k 11, ← umean_mul_left, ← umean_mul_left]
  refine umean_congr fun d => ?_
  rw [← umean_mul_left, ← umean_mul_left]
  refine umean_congr fun sig => ?_
  rw [← umean_mul_left, ← umean_mul_left]
  refine umean_congr fun l => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  unfold S0 S1 PWE.S2 X0 X1 X2
  simp only [pow_one, mul_one]
  have hm1 : ∀ a b c : ℕ, min (min (min a 50 + b) 50 + c) 50 = min (a + (b + c)) 50 := fun a b c => by omega
  rw [hm1, hm1, ← add_assoc, ← add_assoc]
  ring

theorem o13_sum_le {U m : ℕ} [NeZero U] {k q : ℕ} (hk : k < 2) (h13 : 13 ≤ q) (hq : q ≤ 28)
    (h : Cs U m (if k = 0 then 16 else 32) 1) :
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' ≠ p ∧ same13 h 11 p p' then
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p * pathCov U (Set.range H) p) *
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p' * pathCov U (Set.range H) p')
      else 0) ≤ (PWO13.o13B k q : ℚ) / 2 ^ 320 := by
  set ng := if k = 0 then 16 else 32
  have hb := mP_bij h (k := 12) rfl
  let eP : Pth U ≃ (Own0 ng 1 × L16 × L16 × PtM 11) × Leaf :=
    (Equiv.ofBijective _ hb).trans
      { toFun := fun t => ((t.1, t.2.1, t.2.2.1, initPtM 11 t.2.2.2), lastPtM 11 t.2.2.2)
        invFun := fun x => (x.1.1, x.1.2.1, x.1.2.2.1, joinPtM 11 x.1.2.2.2 x.2)
        left_inv := fun ⟨a, b, c, d⟩ => by simp [joinPtM_init_last]
        right_inv := fun ⟨⟨a, b, c, d⟩, l⟩ => by simp [initPtM_joinPtM, lastPtM_joinPtM] }
  have hwt_val : ∀ (H : Fin q → Choice) (p : Pth U),
      wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p * pathCov U (Set.range H) p =
        PWO13.wQ k (min (S0 ls scQ (fun i => dw h (H i)) (dw h (pT p)) (de h (pT p)) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP 12 2 (pT p))
          (fun i => lf16 (H i) 0) (fun i => (de h (H i), wd0 (H i)))
          (fun i => (lf16 (H i) 1, wd1 (H i)), fun i => tp 12 2 (H i))) 50) *
        (X0 (fun _ => 1) 1 (fun i => dw h (H i)) (dw h (pT p)) (de h (pT p)) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP 12 2 (pT p))
          (fun i => lf16 (H i) 0) (fun i => (de h (H i), wd0 (H i)))
          (fun i => (lf16 (H i) 1, wd1 (H i)), fun i => tp 12 2 (H i)) *
        PWL.cL (fun i => PWF.endO 12 (nxO (P512E.nx (dw h (H i)).val (lf16 (H i) 0)) (lf16 (H i) 1)) (tp 12 2 (H i)))
          (PWF.endP 12 (nxO (P512E.nx (dw h (pT p)).val (lf16 (pT p) 0)) (lf16 (pT p) 1)) (tpP 12 2 (pT p)))
          (fun i => PWL.lst (H i))) := fun H p => by
    rw [wt_eq_o13_wQ h k H p]
    have hx := PWF.X0_real h (k := 12) rfl (fun _ => 1) 1 H (pT p)
    have he := fun c => PWF.end_real U c 12 2 le_rfl rfl
    have hcL : PWL.cL (fun i => PWF.endO 12 (nxO (P512E.nx (dw h (H i)).val (lf16 (H i) 0)) (lf16 (H i) 1)) (tp 12 2 (H i)))
        (PWF.endP 12 (nxO (P512E.nx (dw h (pT p)).val (lf16 (pT p) 0)) (lf16 (pT p) 1)) (tpP 12 2 (pT p)))
        (fun i => PWL.lst (H i)) = PWF.rL14 H p := by
      unfold PWF.rL14
      exact congrArg₂ (fun a b => PWL.cL a b fun i => PWL.lst (H i))
        (funext fun i => by rw [PWF.own2 h]; exact (he (H i)).1)
        (by rw [PWF.own2 h]; exact (he (pT p)).2)
    rw [hcL, hx, pow_one, mul_one, PWF.pathCov_eq]; rfl
  have hre : ∀ H : Fin q → Choice,
      (umean (Pth U) fun p => ∑ p' : Pth U,
        if p' ≠ p ∧ same13 h 11 p p' then
          (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p * pathCov U (Set.range H) p) *
          (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H p' * pathCov U (Set.range H) p')
        else 0) =
      umean (Own0 ng 1 × L16 × L16 × PtM 11) fun q0 => umean Leaf fun l => ∑ m ∈ univ.erase l,
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H (eP.symm (q0, l)) * pathCov U (Set.range H) (eP.symm (q0, l))) *
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H (eP.symm (q0, m)) * pathCov U (Set.range H) (eP.symm (q0, m))) := fun H => by
    rw [← umean_equiv eP.symm, umean_prod]
    refine umean_congr fun q0 => umean_congr fun l => ?_
    rw [← eP.symm.sum_comp, Fintype.sum_prod_type]
    have hiff : ∀ (q1 : Own0 ng 1 × L16 × L16 × PtM 11) (m : Leaf),
        (eP.symm (q1, m) ≠ eP.symm (q0, l) ∧ same13 h 11 (eP.symm (q0, l)) (eP.symm (q1, m))) ↔
        (q1 = q0 ∧ m ≠ l) := fun q1 m => by
      have hm_eq : ∀ (qa : Own0 ng 1 × L16 × L16 × PtM 11) (la : Leaf),
          mP h 12 (eP.symm (qa, la)) = (qa.1, qa.2.1, qa.2.2.1, joinPtM 11 qa.2.2.2 la) := fun qa la => by
        have h1 := eP.apply_symm_apply (qa, la)
        have hq' : ((mP h 12 (eP.symm (qa, la))).1, (mP h 12 (eP.symm (qa, la))).2.1,
            (mP h 12 (eP.symm (qa, la))).2.2.1, initPtM 11 (mP h 12 (eP.symm (qa, la))).2.2.2) = qa :=
          congrArg Prod.fst h1
        have h4 : initPtM 11 (mP h 12 (eP.symm (qa, la))).2.2.2 = qa.2.2.2 := congrArg (fun x => x.2.2.2) hq'
        have h5 : lastPtM 11 (mP h 12 (eP.symm (qa, la))).2.2.2 = la := congrArg Prod.snd h1
        have hm := joinPtM_init_last 11 (mP h 12 (eP.symm (qa, la))).2.2.2
        rw [h4, h5] at hm
        exact Prod.ext (congrArg (fun x => x.1) hq')
          (Prod.ext (congrArg (fun x => x.2.1) hq') (Prod.ext (congrArg (fun x => x.2.2.1) hq') hm.symm))
      unfold same13 same13M
      rw [hm_eq q0 l, hm_eq q1 m, eP.symm.injective.ne_iff]
      simp only [sameInit_iff_initPtM, initPtM_joinPtM]
      constructor
      · rintro ⟨hne, h1, h2, h3, h4⟩
        have hq : q1 = q0 := Prod.ext h1.symm (Prod.ext h2.symm (Prod.ext h3.symm h4.symm))
        exact ⟨hq, fun hml => hne (Prod.ext hq hml)⟩
      · rintro ⟨rfl, hml⟩
        exact ⟨fun h => hml (congrArg Prod.snd h), rfl, rfl, rfl, rfl⟩
    have hsum1 : ∀ q1 : Own0 ng 1 × L16 × L16 × PtM 11,
        (∑ m : Leaf, if eP.symm (q1, m) ≠ eP.symm (q0, l) ∧ same13 h 11 (eP.symm (q0, l)) (eP.symm (q1, m)) then
          (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H (eP.symm (q0, l)) * pathCov U (Set.range H) (eP.symm (q0, l))) *
          (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H (eP.symm (q1, m)) * pathCov U (Set.range H) (eP.symm (q1, m)))
        else 0) =
        if q1 = q0 then ∑ m ∈ univ.erase l,
          (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H (eP.symm (q0, l)) * pathCov U (Set.range H) (eP.symm (q0, l))) *
          (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H (eP.symm (q0, m)) * pathCov U (Set.range H) (eP.symm (q0, m)))
        else 0 := fun q1 => by
      simp_rw [hiff]
      by_cases hq1 : q1 = q0
      · subst hq1; simp only [true_and, if_true]
        rw [← Finset.sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext m; simp [mem_erase]
      · simp only [hq1, false_and, if_false, sum_const_zero]
    simp_rw [hsum1, Finset.sum_ite_eq' univ q0, mem_univ, if_true]
  rw [umean_congr hre, umean_comm]
  have neQ : Nonempty (Own0 ng 1 × L16 × L16 × PtM 11) :=
    ⟨((⟨0, by dsimp [ng]; split_ifs <;> omega⟩, ⟨0, by decide⟩), 0, 0,
      (0, (0, (0, (0, (0, (0, (0, (0, (0, (0, (0, ()))))))))))))⟩
  refine le_trans (umean_mono (g := fun _ => (PWO13.o13B k q : ℚ) / 2 ^ 320) fun q0 => ?_) (umean_const _ _).le
  -- Convert the fixed-`q0` expectation over `Choice` into `o13Start` via `um_dat`!
  let F : (Fin q → PWF.Dt ng 1 12) → ℚ := fun D =>
    umean Leaf fun l => ∑ m ∈ univ.erase l,
      let u1 := min (S0 ls scQ (fun i => (D i).1) q0.1.1 q0.1.2 q0.2.1 q0.2.2.1 (joinPth 11 (PWS.toP 11 q0.2.2.2) l)
        (fun i => (D i).2.1) (fun i => (D i).2.2.1) (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2)) 50
      let u2 := min (S0 ls scQ (fun i => (D i).1) q0.1.1 q0.1.2 q0.2.1 q0.2.2.1 (joinPth 11 (PWS.toP 11 q0.2.2.2) m)
        (fun i => (D i).2.1) (fun i => (D i).2.2.1) (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2)) 50
      let c1 := X0 (fun _ => 1) 1 (fun i => (D i).1) q0.1.1 q0.1.2 q0.2.1 q0.2.2.1 (joinPth 11 (PWS.toP 11 q0.2.2.2) l)
        (fun i => (D i).2.1) (fun i => (D i).2.2.1) (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2) *
        PWL.cL (fun i => PWF.endO 12 (nxO (P512E.nx (D i).1.val (D i).2.1) (D i).2.2.2.1.1.1) (D i).2.2.2.1.2)
          (PWF.endP 12 (nxO (P512E.nx q0.1.1.val q0.2.1) q0.2.2.1) (joinPth 11 (PWS.toP 11 q0.2.2.2) l))
          (fun i => (D i).2.2.2.2)
      let c2 := X0 (fun _ => 1) 1 (fun i => (D i).1) q0.1.1 q0.1.2 q0.2.1 q0.2.2.1 (joinPth 11 (PWS.toP 11 q0.2.2.2) m)
        (fun i => (D i).2.1) (fun i => (D i).2.2.1) (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2) *
        PWL.cL (fun i => PWF.endO 12 (nxO (P512E.nx (D i).1.val (D i).2.1) (D i).2.2.2.1.1.1) (D i).2.2.2.1.2)
          (PWF.endP 12 (nxO (P512E.nx q0.1.1.val q0.2.1) q0.2.2.1) (joinPth 11 (PWS.toP 11 q0.2.2.2) m))
          (fun i => (D i).2.2.2.2)
      (PWO13.wQ k u1 * c1) * (PWO13.wQ k u2 * c2)
  have hm_inv : ∀ l : Leaf,
      dw h (pT (eP.symm (q0, l))) = q0.1.1 ∧
      de h (pT (eP.symm (q0, l))) = q0.1.2 ∧
      lf16 (pT (eP.symm (q0, l))) 0 = q0.2.1 ∧
      lf16 (pT (eP.symm (q0, l))) 1 = q0.2.2.1 ∧
      tpP 12 2 (pT (eP.symm (q0, l))) = joinPth 11 (PWS.toP 11 q0.2.2.2) l := fun l => by
    have h1 := eP.apply_symm_apply (q0, l)
    have hq0 : ((mP h 12 (eP.symm (q0, l))).1, (mP h 12 (eP.symm (q0, l))).2.1,
        (mP h 12 (eP.symm (q0, l))).2.2.1, initPtM 11 (mP h 12 (eP.symm (q0, l))).2.2.2) = q0 :=
      congrArg Prod.fst h1
    have h5 : lastPtM 11 (mP h 12 (eP.symm (q0, l))).2.2.2 = l := congrArg Prod.snd h1
    have h1' : dw h (pT (eP.symm (q0, l))) = q0.1.1 := congrArg (fun x => x.1.1) hq0
    have h2' : de h (pT (eP.symm (q0, l))) = q0.1.2 := congrArg (fun x => x.1.2) hq0
    have h2 : lf16 (pT (eP.symm (q0, l))) 0 = q0.2.1 := congrArg (fun x => x.2.1) hq0
    have h3 : lf16 (pT (eP.symm (q0, l))) 1 = q0.2.2.1 := congrArg (fun x => x.2.2.1) hq0
    have h4 : initPtM 11 (mP h 12 (eP.symm (q0, l))).2.2.2 = q0.2.2.2 := congrArg (fun x => x.2.2.2) hq0
    have hpt : ptM 12 2 (pT (eP.symm (q0, l))) = joinPtM 11 q0.2.2.2 l := by
      have hm := joinPtM_init_last 11 (mP h 12 (eP.symm (q0, l))).2.2.2
      rw [h4, h5] at hm; exact hm.symm
    refine ⟨h1', h2', h2, h3, ?_⟩
    rw [← ptM_eq_tpP, hpt, toP_joinPtM]
  have hF : ∀ H : Fin q → Choice,
      (umean Leaf fun l => ∑ m ∈ univ.erase l,
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H (eP.symm (q0, l)) * pathCov U (Set.range H) (eP.symm (q0, l))) *
        (wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1) H (eP.symm (q0, m)) * pathCov U (Set.range H) (eP.symm (q0, m)))) =
      F fun i => dat h 12 (H i) := fun H => by
    refine umean_congr fun l => sum_congr rfl fun m _ => ?_
    obtain ⟨a1, a2, a3, a4, a5⟩ := hm_inv l
    obtain ⟨b1, b2, b3, b4, b5⟩ := hm_inv m
    rw [hwt_val H (eP.symm (q0, l)), hwt_val H (eP.symm (q0, m)), a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]; rfl
  rw [umean_congr hF, um_dat h (k := 12) rfl F, ← o13Start_eq k q0.1.1 q0.1.2 q0.2.1 q0.2.2.1 (PWS.toP 11 q0.2.2.2)]
  exact PWO13_Thy.o13Start_bound hk h13 hq (Fintype.card_fin q) q0.1.1 q0.1.2 q0.2.1 q0.2.2.1 (PWS.toP 11 q0.2.2.2)

/-! #### 2D: Master 3-way split theorem `splitLe_of_cs_o13_smod` -/

theorem splitLe_of_cs_o13_smod {U m : ℕ} [NeZero U] {k q : ℕ} (hk : k < 2) (h13 : 13 ≤ q) (hq : q ≤ 28)
    (h : Cs U m (if k = 0 then 16 else 32) 1) {a b c : ℚ}
    (hPath : PathLeFrac h (if k = 0 then PWF.w0 else PWF.w1) q a b)
    (hSum : (PWSM.smodB k q + PWO13.o13B k q + PWCS.cs1B k q : ℚ) / 2 ^ 320 ≤ c) :
    SplitLe U q a b c := by
  refine hPath.to_split ?_
  set wt := wt_of_tab h (if k = 0 then PWF.w0 else PWF.w1)
  have hw : ∀ H p, 0 ≤ wt H p ∧ wt H p ≤ 1 := PWF.wt_bounds h hPath.1
  have h3way : umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p then 0 else (wt H p * pathCov U (Set.range H) p) * (wt H p' * pathCov U (Set.range H) p')) ≤
      umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
        if p' = p ∨ same2 h 12 p p' ∨ same13 h 11 p p' then 0
        else pathCov U (Set.range H) p * pathCov U (Set.range H) p') +
      umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
        if p' ≠ p ∧ same13 h 11 p p' then (wt H p * pathCov U (Set.range H) p) * (wt H p' * pathCov U (Set.range H) p') else 0) +
      umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
        if p' ≠ p ∧ same2 h 12 p p' then (wt H p * pathCov U (Set.range H) p) * (wt H p' * pathCov U (Set.range H) p') else 0) := by
    rw [← umean_add, ← umean_add]
    refine umean_mono fun H => ?_
    rw [← umean_add, ← umean_add]
    refine umean_mono fun p => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p' _ => ?_
    have hp := pathCov_nn U (Set.range H) p
    have hp' := pathCov_nn U (Set.range H) p'
    have hwp := hw H p
    have hwp' := hw H p'
    have hfp_nn : 0 ≤ wt H p * pathCov U (Set.range H) p := mul_nonneg hwp.1 hp
    have hfp'_nn : 0 ≤ wt H p' * pathCov U (Set.range H) p' := mul_nonneg hwp'.1 hp'
    have hprod_nn : 0 ≤ (wt H p * pathCov U (Set.range H) p) * (wt H p' * pathCov U (Set.range H) p') :=
      mul_nonneg hfp_nn hfp'_nn
    by_cases heq : p' = p
    · simp [heq]
    · by_cases h2 : same2 h 12 p p'
      · by_cases h13' : same13 h 11 p p'
        · simp only [heq, h2, h13', true_or, or_true, ne_eq, not_false_eq_true, true_and, if_true, if_false, zero_add]
          linarith
        · simp only [heq, h2, h13', true_or, or_true, ne_eq, not_false_eq_true, true_and, if_true, if_false, zero_add]
          exact le_rfl
      · by_cases h13' : same13 h 11 p p'
        · simp only [heq, h2, h13', or_true, ne_eq, not_false_eq_true, true_and, if_true, if_false, zero_add, add_zero]
          exact le_rfl
        · simp only [heq, h2, h13', or_false, ne_eq, not_false_eq_true, true_and, if_false, add_zero]
          exact mul_le_mul (by nlinarith) (by nlinarith) hfp'_nn hp
  have hMod : umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p ∨ same2 h 12 p p' ∨ same13 h 11 p p' then 0
      else pathCov U (Set.range H) p * pathCov U (Set.range H) p') ≤ (PWSM.smodB k q : ℚ) / 2 ^ 320 := by
    rw [pairMod_real h (k := 11) rfl]
    have hng_eq : (if k = 0 then 16 else 32) = (if k = 0 then 8 else 16) * 2 := by split_ifs <;> rfl
    rw [hng_eq]
    exact pairSumMod_le h13 hq hk
  have hO13 := o13_sum_le hk h13 hq h
  have hCS := cs_sum_le hk h13 hq h
  refine h3way.trans ?_
  calc _ ≤ (PWSM.smodB k q : ℚ) / 2 ^ 320 + (PWO13.o13B k q : ℚ) / 2 ^ 320 + (PWCS.cs1B k q : ℚ) / 2 ^ 320 :=
        add_le_add (add_le_add hMod hO13) hCS
    _ = (PWSM.smodB k q + PWO13.o13B k q + PWCS.cs1B k q : ℚ) / 2 ^ 320 := by ring
    _ ≤ c := hSum

end PWP
end
