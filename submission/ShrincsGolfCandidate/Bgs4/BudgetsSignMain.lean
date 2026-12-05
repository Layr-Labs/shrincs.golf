import ShrincsGolfCandidate.Bgs4.BudgetsSignPot

/-!
# `S = 2,899 B` SIGN compression budget: assembly (EXT-11)

`V_signIdeal_le : V zSign (signIdeal (sk, msg)) ∅ ≤ 2^16` for every key and message, i.e.
`E_RO[2^(16 · N_sign / BUDGET_SIGN)] ≤ 2^16` for the memoized signer. The potential is
`Wpot t j = Ujt j` (contracting regime, `j < JJ`, per-level check `LevelOK`) and `Ω · Λ_j^t` with
`Λ_j = zr (1 + κ j)` above (growing regime; `κ·M ≤ 1/2`, `(1 + κ)^M ≤ 33/20`).
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open scoped BigOperators ENNReal

theorem HB_mono (L0 : Nat) : ∀ rem {X Y : ENNReal}, X ≤ Y → HB L0 rem X ≤ HB L0 rem Y := by
  intro rem
  induction rem with
  | zero => intro X Y _; simp [HB]
  | succ rem ih =>
    intro X Y hXY
    unfold HB
    refine mul_le_mul' le_rfl ?_
    split_ifs
    · exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ih hXY))) (mul_le_mul' le_rfl hXY)
    · exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (ih hXY)) hXY)

theorem skip_card_le (m : MemoPR) :
    ((Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true)).card ≤
      2 ^ 28 * (m.b2.card + m.b3.card) := by
  have hsub : (Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true) ⊆
      (m.b3.biUnion fun x => (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ 28 = x)) ∪
      (m.b2.biUnion fun x => (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ 18 = x)) := by
    intro pos hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hr, hs⟩ := hp
    have hs' : pos / 2 ^ 28 ∈ m.b3 ∨ pos / 2 ^ 18 ∈ m.b2 := by
      simpa [memoSkip, memoIdx, htBitOffset] using hs
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    rcases hs' with h3 | h2
    · exact Or.inl ⟨_, h3, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
    · exact Or.inr ⟨_, h2, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
  have h3 := Finset.card_biUnion_le_card_mul m.b3
    (fun x => (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ 28 = x)) (2 ^ 28)
    (fun x _ => card_prefix_class_le _ _ _)
  have h2 := Finset.card_biUnion_le_card_mul m.b2
    (fun x => (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ 18 = x)) (2 ^ 18)
    (fun x _ => card_prefix_class_le _ _ _)
  have hu := Finset.card_union_le
    (m.b3.biUnion fun x => (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ 28 = x))
    (m.b2.biUnion fun x => (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ 18 = x))
  have hc := Finset.card_le_card hsub
  have h218 : m.b2.card * 2 ^ 18 ≤ m.b2.card * 2 ^ 28 := Nat.mul_le_mul_left _ (by norm_num)
  have : 2 ^ 28 * (m.b2.card + m.b3.card) = m.b2.card * 2 ^ 28 + m.b3.card * 2 ^ 28 := by ring
  omega

theorem sum_ite_skip (m : MemoPR) (Wj FB : ENNReal) :
    ∑ pos ∈ Finset.range POS_LIMIT, (if memoSkip m pos = true then Wj else FB) =
      (((Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true)).card : ENNReal) * Wj +
      (((Finset.range POS_LIMIT).filter (fun pos => ¬ memoSkip m pos = true)).card : ENNReal) * FB := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem sum_ite_danger (c : RCache) (m : MemoPR) (DB : ENNReal) :
    ∑ pos ∈ Finset.range POS_LIMIT, (if pos ∈ dangerSet c m then DB else 0) ≤
      ((dangerSet c m).card : ENNReal) * DB := by
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul' (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) le_rfl

theorem failMass_decodeHMsg_eq : failMass decodeHMsg = ENNReal.ofReal fmMsgR := by
  rw [failMass_decodeHMsg, fmMsgR, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

theorem posWeight_eq : posWeight = ENNReal.ofReal pwR := by
  rw [posWeight, pwR, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

theorem fmMsgR_nonneg : 0 ≤ fmMsgR := by unfold fmMsgR; positivity
theorem pwR_nonneg : 0 ≤ pwR := by unfold pwR; positivity
theorem zrR_nonneg : 0 ≤ zrR := by unfold zrR; norm_num
theorem zFr_nonneg : 0 ≤ zFr := by unfold zFr; norm_num
theorem a0R_nonneg : 0 ≤ a0R := by unfold a0R; norm_num
theorem b0R_nonneg : 0 ≤ b0R := by unfold b0R; norm_num
theorem a2R_nonneg : 0 ≤ a2R := by unfold a2R; norm_num
theorem b2R_nonneg : 0 ≤ b2R := by unfold b2R; norm_num

theorem fm_pw_sum : fmMsgR + pwR * (POS_LIMIT : ℝ) = 1 := by
  unfold fmMsgR pwR POS_LIMIT HMSG_PASS HMSG_MULT T_GATE HT_INST BGS_Q4 BGS_NP
  norm_num

/-- Generic conversion of one trial's bound to `ℝ`. -/
theorem trial_to_real {W FB DB : ENNReal} {w fb db : ℝ} (cs cn cd : Nat) {CS CN CD : ℝ}
    (hw : W = ENNReal.ofReal w) (hfb : FB ≤ ENNReal.ofReal fb) (hdb : DB ≤ ENNReal.ofReal db)
    (hw0 : 0 ≤ w) (hfb0 : 0 ≤ fb) (hdb0 : 0 ≤ db)
    (hcs : (cs : ℝ) ≤ CS) (hcn : (cn : ℝ) ≤ CN) (hcd : (cd : ℝ) ≤ CD) :
    zSign * (failMass decodeHMsg * W + posWeight * ((cs : ENNReal) * W + (cn : ENNReal) * FB +
      (cd : ENNReal) * DB)) ≤
      ENNReal.ofReal (zrR * (fmMsgR * w + pwR * (CS * w + CN * fb + CD * db))) := by
  have hCS : 0 ≤ CS := le_trans (Nat.cast_nonneg _) hcs
  have hCN : 0 ≤ CN := le_trans (Nat.cast_nonneg _) hcn
  have hCD : 0 ≤ CD := le_trans (Nat.cast_nonneg _) hcd
  have hcsE : (cs : ENNReal) ≤ ENNReal.ofReal CS := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcs
  have hcnE : (cn : ENNReal) ≤ ENNReal.ofReal CN := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcn
  have hcdE : (cd : ENNReal) ≤ ENNReal.ofReal CD := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcd
  calc zSign * (failMass decodeHMsg * W + posWeight * ((cs : ENNReal) * W + (cn : ENNReal) * FB +
        (cd : ENNReal) * DB))
      ≤ ENNReal.ofReal zrR * (ENNReal.ofReal fmMsgR * ENNReal.ofReal w + ENNReal.ofReal pwR *
          (ENNReal.ofReal CS * ENNReal.ofReal w + ENNReal.ofReal CN * ENNReal.ofReal fb +
            ENNReal.ofReal CD * ENNReal.ofReal db)) := by
        rw [failMass_decodeHMsg_eq, posWeight_eq, hw]
        gcongr
        · exact zSign_le_zr
    _ = ENNReal.ofReal (zrR * (fmMsgR * w + pwR * (CS * w + CN * fb + CD * db))) := by
        rw [← ENNReal.ofReal_mul fmMsgR_nonneg, ← ENNReal.ofReal_mul hCS, ← ENNReal.ofReal_mul hCN,
          ← ENNReal.ofReal_mul hCD, ← ENNReal.ofReal_add (mul_nonneg hCS hw0) (mul_nonneg hCN hfb0),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hCS hw0) (mul_nonneg hCN hfb0)) (mul_nonneg hCD hdb0),
          ← ENNReal.ofReal_mul pwR_nonneg,
          ← ENNReal.ofReal_add (mul_nonneg fmMsgR_nonneg hw0) (mul_nonneg pwR_nonneg
            (add_nonneg (add_nonneg (mul_nonneg hCS hw0) (mul_nonneg hCN hfb0)) (mul_nonneg hCD hdb0))),
          ← ENNReal.ofReal_mul zrR_nonneg]

/-! ### Growing regime -/

noncomputable def ΩR : ℝ := 42894
noncomputable def κR : ℝ := (3487 : ℝ) / 1000000000000
noncomputable def LamR (j : Nat) : ℝ := zrR * (1 + κR * j)

theorem κR_nonneg : 0 ≤ κR := by unfold κR; norm_num
theorem one_le_zrR : 1 ≤ zrR := by unfold zrR; norm_num

theorem lam_ge_one (j : Nat) : 1 ≤ LamR j := by
  unfold LamR
  have : 1 ≤ 1 + κR * j := by have := κR_nonneg; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  nlinarith [one_le_zrR]

theorem lam_succ_le (j : Nat) : LamR (j + 1) ≤ LamR j * (1 + κR) := by
  unfold LamR
  push_cast
  have hk := κR_nonneg
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hz := zrR_nonneg
  have : 1 + κR * (j + 1) ≤ (1 + κR * j) * (1 + κR) := by nlinarith [mul_nonneg hk (mul_nonneg hk hj)]
  calc zrR * (1 + κR * (j + 1)) ≤ zrR * ((1 + κR * j) * (1 + κR)) := mul_le_mul_of_nonneg_left this hz
    _ = zrR * (1 + κR * j) * (1 + κR) := by ring

theorem exp_half_le : Real.exp (1 / 2) ≤ 33 / 20 := by
  have h := Real.exp_one_lt_d9
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

theorem M_kappa_le : (M_FTS : ℝ) * κR ≤ 1 / 2 := by
  unfold M_FTS FTS_CTR_BITS κR; norm_num

theorem one_add_kappa_pow_le (t : Nat) (ht : t ≤ M_FTS) : (1 + κR) ^ t ≤ 33 / 20 := by
  have hk := κR_nonneg
  calc (1 + κR) ^ t ≤ (1 + κR) ^ M_FTS := pow_le_pow_right₀ (by linarith) ht
    _ ≤ Real.exp κR ^ M_FTS := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp κR]) _
    _ = Real.exp (M_FTS * κR) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr M_kappa_le
    _ ≤ 33 / 20 := exp_half_le

theorem lam_pow_succ_le (j t : Nat) (ht : t ≤ M_FTS) : LamR (j + 1) ^ t ≤ 33 / 20 * LamR j ^ t := by
  have h1 : 0 ≤ LamR (j + 1) := le_trans zero_le_one (lam_ge_one _)
  calc LamR (j + 1) ^ t ≤ (LamR j * (1 + κR)) ^ t := pow_le_pow_left₀ h1 (lam_succ_le j) t
    _ = LamR j ^ t * (1 + κR) ^ t := mul_pow _ _ _
    _ ≤ LamR j ^ t * (33 / 20) := mul_le_mul_of_nonneg_left (one_add_kappa_pow_le t ht)
        (pow_nonneg (le_trans zero_le_one (lam_ge_one _)) _)
    _ = 33 / 20 * LamR j ^ t := mul_comm _ _

theorem lam_boundary (t : Nat) (ht : t ≤ M_FTS) : LamR JJ ^ t ≤ 2 ^ 649 := by
  have hk := κR_nonneg
  have hz1 := one_le_zrR
  calc LamR JJ ^ t ≤ LamR JJ ^ M_FTS := pow_le_pow_right₀ (lam_ge_one _) ht
    _ = zrR ^ M_FTS * (1 + κR * JJ) ^ M_FTS := by unfold LamR; rw [mul_pow]
    _ ≤ Real.exp (zrR - 1) ^ M_FTS * Real.exp (κR * JJ) ^ M_FTS := by
        gcongr
        · linarith [Real.add_one_le_exp (zrR - 1)]
        · have : (0 : ℝ) ≤ κR * JJ := mul_nonneg hk (Nat.cast_nonneg _)
          linarith [Real.add_one_le_exp (κR * JJ)]
    _ = Real.exp (M_FTS * (zrR - 1) + M_FTS * κR * JJ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (649 * Real.log 2) := by
        apply Real.exp_le_exp.mpr
        have hl := Real.log_two_gt_d9
        unfold M_FTS FTS_CTR_BITS zrR κR JJ
        norm_num
        nlinarith [hl]
    _ = 2 ^ 649 := by
        rw [show (649 : ℝ) * Real.log 2 = (((649 : Nat) : ℝ)) * Real.log 2 by norm_num, Real.exp_nat_mul,
          Real.exp_log (by norm_num)]

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1000 in
theorem Ujt_JJ_eq : Ujt JJ = ΩR * 2 ^ 649 := by
  rw [Ujt_JJ]; unfold ΩR
  have h : (100199079860370658154697940405713047598064713518038901587079108537739012619391492002193727553867432356917802612147076355678556825763163155198489423179860303560131102495748712841653660468339621052284928 : ℕ) = 42894 * 2 ^ 649 := by norm_num
  exact_mod_cast h

/-- Growing-regime constants: `(G2)` the danger weight fits `κ`, `(G3)` a fresh attempt stays below `W`. -/
theorem growing_G2 : pwR * 512 * (zFr * (a2R / ΩR + b2R * (33 / 20))) ≤ κR := by
  unfold pwR zFr a2R b2R ΩR κR HMSG_MULT T_GATE BGS_Q4 BGS_NP; norm_num

theorem growing_G3 : zFr * a0R / ΩR + zFr * b0R * (33 / 20) ≤ 1 := by
  unfold zFr a0R b0R ΩR; norm_num


/-! ### The potential and the loop bound -/

noncomputable def Wpot (t j : Nat) : ENNReal :=
  if j < JJ then ENNReal.ofReal (Ujt j / K_T3) else ENNReal.ofReal ((ΩR * LamR j ^ t) / K_T3)

theorem ΩR_pos : 0 < ΩR := by unfold ΩR; norm_num

theorem K_T3_le_Ujt {j : Nat} (hj : j < JJ) : K_T3 ≤ Ujt j := by
  have h1 := (levelOK_all j hj).1
  have hU0 : 0 ≤ Ujt j := le_trans zero_le_one (levelOK_all j hj).2
  have hU1 : 0 ≤ Ujt (j + 1) := by
    by_cases h : j + 1 < JJ
    · exact le_trans zero_le_one (levelOK_all (j + 1) h).2
    · have hJ : j + 1 = JJ := by omega
      rw [hJ, Ujt_JJ_eq]; exact mul_nonneg ΩR_pos.le (by positivity)
  have h1m : (0 : ℝ) < 1 - zrR * fmMsgR := by
    simp only [zrR, fmMsgR, HMSG_PASS, T_GATE, HT_INST, BGS_Q4, BGS_NP]
    norm_num
  have hpos : K_T3 * (1 - zrR * fmMsgR) ≤ zrR * (pwR * ((POS_LIMIT : ℝ) * (zFr * a0R))) := by
    simp only [K_T3, zrR, fmMsgR, pwR, POS_LIMIT, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4, BGS_NP, zFr, a0R]
    norm_num
  have hterm2 : 0 ≤ 2 ^ 28 * (j : ℝ) * Ujt j := by positivity
  have hterm3 : 0 ≤ (POS_LIMIT : ℝ) * (zFr * (b0R * Ujt (j + 1))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zFr_nonneg (mul_nonneg b0R_nonneg hU1))
  have hterm4 : 0 ≤ 512 * (j : ℝ) * (zFr * (a2R + b2R * Ujt (j + 1))) :=
    mul_nonneg (by positivity) (mul_nonneg zFr_nonneg (add_nonneg a2R_nonneg (mul_nonneg b2R_nonneg hU1)))
  have hinner : fmMsgR * Ujt j + pwR * ((POS_LIMIT : ℝ) * (zFr * a0R)) ≤
      fmMsgR * Ujt j + pwR * (2 ^ 28 * (j : ℝ) * Ujt j +
        (POS_LIMIT : ℝ) * (zFr * (a0R + b0R * Ujt (j + 1))) +
        512 * (j : ℝ) * (zFr * (a2R + b2R * Ujt (j + 1)))) := by
    have hsplit : (POS_LIMIT : ℝ) * (zFr * (a0R + b0R * Ujt (j + 1))) =
        (POS_LIMIT : ℝ) * (zFr * a0R) + (POS_LIMIT : ℝ) * (zFr * (b0R * Ujt (j + 1))) := by ring
    rw [hsplit]
    have hpw := pwR_nonneg
    nlinarith
  have hmul : zrR * (fmMsgR * Ujt j + pwR * ((POS_LIMIT : ℝ) * (zFr * a0R))) ≤
      zrR * (fmMsgR * Ujt j + pwR * (2 ^ 28 * (j : ℝ) * Ujt j +
        (POS_LIMIT : ℝ) * (zFr * (a0R + b0R * Ujt (j + 1))) +
        512 * (j : ℝ) * (zFr * (a2R + b2R * Ujt (j + 1))))) :=
    mul_le_mul_of_nonneg_left hinner zrR_nonneg
  nlinarith

theorem Wpot_ge_one (t j : Nat) : 1 ≤ Wpot t j := by
  unfold Wpot
  split_ifs with h
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div K_T3_pos).mpr (K_T3_le_Ujt h))
  · rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [one_le_div K_T3_pos]
    have h1 : K_T3 ≤ ΩR := by unfold K_T3 ΩR; norm_num
    have h2 : 1 ≤ LamR j ^ t := one_le_pow₀ (lam_ge_one j)
    nlinarith [ΩR_pos]

theorem Ujt_succ_nonneg {j : Nat} (hj : j < JJ) : 0 ≤ Ujt (j + 1) := by
  by_cases h : j + 1 < JJ
  · exact le_trans zero_le_one (levelOK_all (j + 1) h).2
  · have hJ : j + 1 = JJ := by omega
    rw [hJ, Ujt_JJ_eq]; exact mul_nonneg ΩR_pos.le (by positivity)

theorem Wpot_succ_le (t j : Nat) (hj : j < JJ) (ht : t ≤ M_FTS) :
    Wpot t (j + 1) ≤ ENNReal.ofReal (Ujt (j + 1) / K_T3) := by
  unfold Wpot
  split_ifs with h
  · exact le_rfl
  · have hJ : j + 1 = JJ := by omega
    rw [hJ, Ujt_JJ_eq]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (lam_boundary t ht) ΩR_pos.le) K_T3_pos.le)

theorem fresh_fits_real (j t : Nat) (ht : t ≤ M_FTS) :
    zFr * (a0R + b0R * (ΩR * LamR (j + 1) ^ t)) ≤ ΩR * LamR j ^ t := by
  have hL : 1 ≤ LamR j ^ t := one_le_pow₀ (lam_ge_one j)
  have hL1 := lam_pow_succ_le j t ht
  have hΩ0 : ΩR ≠ 0 := ΩR_pos.ne'
  have h1 : zFr * a0R ≤ zFr * a0R * LamR j ^ t :=
    le_mul_of_one_le_right (mul_nonneg zFr_nonneg a0R_nonneg) hL
  have h2 : zFr * b0R * ΩR * LamR (j + 1) ^ t ≤ zFr * b0R * ΩR * (33 / 20 * LamR j ^ t) :=
    mul_le_mul_of_nonneg_left hL1 (mul_nonneg (mul_nonneg zFr_nonneg b0R_nonneg) ΩR_pos.le)
  calc zFr * (a0R + b0R * (ΩR * LamR (j + 1) ^ t))
      = zFr * a0R + zFr * b0R * ΩR * LamR (j + 1) ^ t := by ring
    _ ≤ zFr * a0R * LamR j ^ t + zFr * b0R * ΩR * (33 / 20 * LamR j ^ t) := add_le_add h1 h2
    _ = (zFr * a0R / ΩR + zFr * b0R * (33 / 20)) * (ΩR * LamR j ^ t) := by field_simp
    _ ≤ 1 * (ΩR * LamR j ^ t) :=
        mul_le_mul_of_nonneg_right growing_G3 (mul_nonneg ΩR_pos.le (le_trans zero_le_one hL))
    _ = ΩR * LamR j ^ t := one_mul _

theorem growing_real (j t : Nat) (ht : t ≤ M_FTS) (fb : ℝ) :
    zrR * (fmMsgR * (ΩR * LamR j ^ t) + pwR * ((POS_LIMIT : ℝ) * (ΩR * LamR j ^ t) + 0 * fb +
      512 * (j : ℝ) * (zFr * (a2R + b2R * (ΩR * LamR (j + 1) ^ t))))) ≤ ΩR * LamR j ^ (t + 1) := by
  have hL : 1 ≤ LamR j ^ t := one_le_pow₀ (lam_ge_one j)
  have hL0 : 0 ≤ LamR j ^ t := le_trans zero_le_one hL
  have hL1 := lam_pow_succ_le j t ht
  have hΩ0 : ΩR ≠ 0 := ΩR_pos.ne'
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hinner : a2R + b2R * (ΩR * LamR (j + 1) ^ t) ≤ a2R * LamR j ^ t + b2R * (ΩR * (33 / 20 * LamR j ^ t)) := by
    have e1 : a2R ≤ a2R * LamR j ^ t := le_mul_of_one_le_right a2R_nonneg hL
    have e2 : b2R * (ΩR * LamR (j + 1) ^ t) ≤ b2R * (ΩR * (33 / 20 * LamR j ^ t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1 ΩR_pos.le) b2R_nonneg
    linarith
  have key : pwR * (512 * (j : ℝ) * (zFr * (a2R + b2R * (ΩR * LamR (j + 1) ^ t)))) ≤
      κR * j * (ΩR * LamR j ^ t) := by
    calc pwR * (512 * (j : ℝ) * (zFr * (a2R + b2R * (ΩR * LamR (j + 1) ^ t))))
        ≤ pwR * (512 * (j : ℝ) * (zFr * (a2R * LamR j ^ t + b2R * (ΩR * (33 / 20 * LamR j ^ t))))) := by
          apply mul_le_mul_of_nonneg_left _ pwR_nonneg
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hinner zFr_nonneg
      _ = pwR * 512 * (zFr * (a2R / ΩR + b2R * (33 / 20))) * (j * (ΩR * LamR j ^ t)) := by
          field_simp
      _ ≤ κR * (j * (ΩR * LamR j ^ t)) :=
          mul_le_mul_of_nonneg_right growing_G2 (mul_nonneg hj0 (mul_nonneg ΩR_pos.le hL0))
      _ = κR * j * (ΩR * LamR j ^ t) := by ring
  calc zrR * (fmMsgR * (ΩR * LamR j ^ t) + pwR * ((POS_LIMIT : ℝ) * (ΩR * LamR j ^ t) + 0 * fb +
        512 * (j : ℝ) * (zFr * (a2R + b2R * (ΩR * LamR (j + 1) ^ t)))))
      = zrR * ((fmMsgR + pwR * (POS_LIMIT : ℝ)) * (ΩR * LamR j ^ t) +
          pwR * (512 * (j : ℝ) * (zFr * (a2R + b2R * (ΩR * LamR (j + 1) ^ t))))) := by ring
    _ = zrR * (ΩR * LamR j ^ t + pwR * (512 * (j : ℝ) * (zFr * (a2R + b2R * (ΩR * LamR (j + 1) ^ t))))) := by
        rw [fm_pw_sum, one_mul]
    _ ≤ zrR * (ΩR * LamR j ^ t + κR * j * (ΩR * LamR j ^ t)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl key) zrR_nonneg
    _ = ΩR * (LamR j ^ t * LamR j) := by unfold LamR; ring
    _ = ΩR * LamR j ^ (t + 1) := by rw [pow_succ]

/-- **Loop bound.** From any cache and memo satisfying the invariant at trial `i` after `j` rejections, the memoized
    loop with `t` remaining trials has moment `≤ Wpot t j`. -/
theorem V_loop_bound (skSeed : BitVec 128) (t3 : Nat → Nat → Node) (r0 : RVal) (msg : Message) :
    ∀ t i c m j k, LoopInv r0 msg c m i j → i + t ≤ M_FTS →
      V zSign (signTryLoopMemo skSeed t3 r0 msg t i m k) c ≤ Wpot t j := by
  intro t
  induction t with
  | zero =>
    intro i c m j k _ _
    simp only [signTryLoopMemo, V_pure]
    exact Wpot_ge_one 0 j
  | succ t ih =>
    intro i c m j k hinv hi
    have ht : t ≤ M_FTS := by omega
    refine le_trans (V_trial_step skSeed t3 r0 msg hSf_all t i j m c hinv hi (Wpot t) (Wpot_ge_one t) k
      (fun c' m' j' k' h' => ih (i + 1) c' m' j' k' h' (by omega))) ?_
    rw [Finset.sum_add_distrib, sum_ite_skip]
    have hD := sum_ite_danger c m (zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot t (j + 1)))
    have hcd : ((dangerSet c m).card : ℝ) ≤ 512 * j := by exact_mod_cast hinv.hdanger
    have hKpos : 0 < K_T3 := K_T3_pos
    by_cases hj : j < JJ
    · have hW : Wpot t j = ENNReal.ofReal (Ujt j / K_T3) := by unfold Wpot; rw [if_pos hj]
      have hW1 := Wpot_succ_le t j hj ht
      have hU1 := Ujt_succ_nonneg hj
      have hFB : zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (Wpot t (j + 1)) ≤
          ENNReal.ofReal ((zFr * (a0R + b0R * Ujt (j + 1))) / K_T3) :=
        (mul_le_mul' le_rfl (HB_mono 0 D_LAYERS hW1)).trans (HB0_carry_le hU1)
      have hDB : zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot t (j + 1)) ≤
          ENNReal.ofReal ((zFr * (a2R + b2R * Ujt (j + 1))) / K_T3) :=
        (mul_le_mul' le_rfl (HB_mono 2 D_LAYERS hW1)).trans (HB2_carry_le hU1)
      have hcs : (((Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true)).card : ℝ) ≤
          2 ^ 28 * j := by
        have h1 := skip_card_le m
        have h2 := hinv.hmemo
        have : ((Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true)).card ≤ 2 ^ 28 * j :=
          h1.trans (Nat.mul_le_mul_left _ h2)
        exact_mod_cast this
      have hcn : (((Finset.range POS_LIMIT).filter (fun pos => ¬ memoSkip m pos = true)).card : ℝ) ≤
          POS_LIMIT := by
        have := Finset.card_filter_le (Finset.range POS_LIMIT) (fun pos => ¬ memoSkip m pos = true)
        rw [Finset.card_range] at this
        exact_mod_cast this
      have hU0 : 0 ≤ Ujt j := le_trans zero_le_one (levelOK_all j hj).2
      have hreal : zrR * (fmMsgR * (Ujt j / K_T3) + pwR * (2 ^ 28 * (j : ℝ) * (Ujt j / K_T3) +
            (POS_LIMIT : ℝ) * ((zFr * (a0R + b0R * Ujt (j + 1))) / K_T3) +
            512 * (j : ℝ) * ((zFr * (a2R + b2R * Ujt (j + 1))) / K_T3))) ≤ Ujt j / K_T3 := by
        have hfactor : zrR * (fmMsgR * (Ujt j / K_T3) + pwR * (2 ^ 28 * (j : ℝ) * (Ujt j / K_T3) +
            (POS_LIMIT : ℝ) * ((zFr * (a0R + b0R * Ujt (j + 1))) / K_T3) +
            512 * (j : ℝ) * ((zFr * (a2R + b2R * Ujt (j + 1))) / K_T3))) =
            (zrR * (fmMsgR * Ujt j + pwR * (2 ^ 28 * (j : ℝ) * Ujt j +
              (POS_LIMIT : ℝ) * (zFr * (a0R + b0R * Ujt (j + 1))) +
              512 * (j : ℝ) * (zFr * (a2R + b2R * Ujt (j + 1)))))) / K_T3 := by ring
        rw [hfactor]
        exact div_le_div_of_nonneg_right (levelOK_all j hj).1 hKpos.le
      calc zSign * (failMass decodeHMsg * Wpot t j + posWeight *
            ((((Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true)).card : ENNReal) * Wpot t j +
              (((Finset.range POS_LIMIT).filter (fun pos => ¬ memoSkip m pos = true)).card : ENNReal) *
                (zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (Wpot t (j + 1))) +
              ∑ pos ∈ Finset.range POS_LIMIT, (if pos ∈ dangerSet c m then
                zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot t (j + 1)) else 0)))
          ≤ zSign * (failMass decodeHMsg * Wpot t j + posWeight *
            ((((Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true)).card : ENNReal) * Wpot t j +
              (((Finset.range POS_LIMIT).filter (fun pos => ¬ memoSkip m pos = true)).card : ENNReal) *
                (zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (Wpot t (j + 1))) +
              ((dangerSet c m).card : ENNReal) * (zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot t (j + 1))))) := by
            gcongr
        _ ≤ ENNReal.ofReal (zrR * (fmMsgR * (Ujt j / K_T3) + pwR * (2 ^ 28 * (j : ℝ) * (Ujt j / K_T3) +
              (POS_LIMIT : ℝ) * ((zFr * (a0R + b0R * Ujt (j + 1))) / K_T3) +
              512 * (j : ℝ) * ((zFr * (a2R + b2R * Ujt (j + 1))) / K_T3)))) :=
            trial_to_real _ _ _ hW hFB hDB (div_nonneg hU0 hKpos.le)
              (div_nonneg (mul_nonneg zFr_nonneg (add_nonneg a0R_nonneg (mul_nonneg b0R_nonneg hU1))) hKpos.le)
              (div_nonneg (mul_nonneg zFr_nonneg (add_nonneg a2R_nonneg (mul_nonneg b2R_nonneg hU1))) hKpos.le)
              hcs hcn hcd
        _ ≤ ENNReal.ofReal (Ujt j / K_T3) := ENNReal.ofReal_le_ofReal hreal
        _ = Wpot (t + 1) j := by unfold Wpot; rw [if_pos hj]
    · have hW : Wpot t j = ENNReal.ofReal ((ΩR * LamR j ^ t) / K_T3) := by unfold Wpot; rw [if_neg hj]
      have hW1 : Wpot t (j + 1) = ENNReal.ofReal ((ΩR * LamR (j + 1) ^ t) / K_T3) := by
        unfold Wpot; rw [if_neg (by omega)]
      have hX : 0 ≤ ΩR * LamR (j + 1) ^ t :=
        mul_nonneg ΩR_pos.le (pow_nonneg (le_trans zero_le_one (lam_ge_one _)) _)
      have hWn : 0 ≤ ΩR * LamR j ^ t :=
        mul_nonneg ΩR_pos.le (pow_nonneg (le_trans zero_le_one (lam_ge_one _)) _)
      have hFBW : zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (Wpot t (j + 1)) ≤ Wpot t j := by
        rw [hW1, hW]
        exact (HB0_carry_le hX).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (fresh_fits_real j t ht) hKpos.le))
      have hDB : zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot t (j + 1)) ≤
          ENNReal.ofReal ((zFr * (a2R + b2R * (ΩR * LamR (j + 1) ^ t))) / K_T3) := by
        rw [hW1]; exact HB2_carry_le hX
      have hcard : ((Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true)).card +
          ((Finset.range POS_LIMIT).filter (fun pos => ¬ memoSkip m pos = true)).card = POS_LIMIT := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
      have hrealG : zrR * (fmMsgR * ((ΩR * LamR j ^ t) / K_T3) + pwR * ((POS_LIMIT : ℝ) * ((ΩR * LamR j ^ t) / K_T3) +
            0 * ((ΩR * LamR j ^ t) / K_T3) +
            512 * (j : ℝ) * ((zFr * (a2R + b2R * (ΩR * LamR (j + 1) ^ t))) / K_T3))) ≤
          (ΩR * LamR j ^ (t + 1)) / K_T3 := by
        have hfactor : zrR * (fmMsgR * ((ΩR * LamR j ^ t) / K_T3) + pwR * ((POS_LIMIT : ℝ) * ((ΩR * LamR j ^ t) / K_T3) +
            0 * ((ΩR * LamR j ^ t) / K_T3) +
            512 * (j : ℝ) * ((zFr * (a2R + b2R * (ΩR * LamR (j + 1) ^ t))) / K_T3))) =
            (zrR * (fmMsgR * (ΩR * LamR j ^ t) + pwR * ((POS_LIMIT : ℝ) * (ΩR * LamR j ^ t) +
              0 * (ΩR * LamR j ^ t) + 512 * (j : ℝ) * (zFr * (a2R + b2R * (ΩR * LamR (j + 1) ^ t)))))) / K_T3 := by
          ring
        rw [hfactor]
        exact div_le_div_of_nonneg_right (growing_real j t ht _) hKpos.le
      calc zSign * (failMass decodeHMsg * Wpot t j + posWeight *
            ((((Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true)).card : ENNReal) * Wpot t j +
              (((Finset.range POS_LIMIT).filter (fun pos => ¬ memoSkip m pos = true)).card : ENNReal) *
                (zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (Wpot t (j + 1))) +
              ∑ pos ∈ Finset.range POS_LIMIT, (if pos ∈ dangerSet c m then
                zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot t (j + 1)) else 0)))
          ≤ zSign * (failMass decodeHMsg * Wpot t j + posWeight *
            ((((Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true)).card : ENNReal) * Wpot t j +
              (((Finset.range POS_LIMIT).filter (fun pos => ¬ memoSkip m pos = true)).card : ENNReal) * Wpot t j +
              ((dangerSet c m).card : ENNReal) * (zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot t (j + 1))))) := by
            gcongr
        _ = zSign * (failMass decodeHMsg * Wpot t j + posWeight *
            (((POS_LIMIT : Nat) : ENNReal) * Wpot t j + ((0 : Nat) : ENNReal) * Wpot t j +
              ((dangerSet c m).card : ENNReal) * (zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot t (j + 1))))) := by
            rw [← add_mul, ← Nat.cast_add, hcard, Nat.cast_zero, zero_mul, add_zero]
        _ ≤ ENNReal.ofReal (zrR * (fmMsgR * ((ΩR * LamR j ^ t) / K_T3) + pwR * ((POS_LIMIT : ℝ) * ((ΩR * LamR j ^ t) / K_T3) +
              0 * ((ΩR * LamR j ^ t) / K_T3) + 512 * (j : ℝ) * ((zFr * (a2R + b2R * (ΩR * LamR (j + 1) ^ t))) / K_T3)))) :=
            trial_to_real _ _ _ hW (le_of_eq hW) hDB (div_nonneg hWn hKpos.le) (div_nonneg hWn hKpos.le)
              (div_nonneg (mul_nonneg zFr_nonneg (add_nonneg a2R_nonneg (mul_nonneg b2R_nonneg hX))) hKpos.le)
              (by norm_num) (by norm_num) hcd
        _ ≤ ENNReal.ofReal ((ΩR * LamR j ^ (t + 1)) / K_T3) := ENNReal.ofReal_le_ofReal hrealG
        _ = Wpot (t + 1) j := by unfold Wpot; rw [if_neg hj]

theorem final_num : zrR * Ujt 0 ≤ 2 ^ 16 := by
  simp only [Ujt, zrR]; norm_num

/-- **SIGN exponential moment (`2,889 B` generalized carry + memoized path rejection)**:
    `E_RO[2^(16 N_sign / BUDGET_SIGN)] ≤ 2^16`. -/
theorem V_signIdeal_le (sk : SecretKey) (msg : Message) :
    V zSign (signIdeal (sk, msg)) ∅ ≤ (2 : ENNReal) ^ 16 := by
  unfold signIdeal
  dsimp only
  have hprfOnly : OnlyQueries (fun q => queryTag q = TAG_PRF_MSG) (hQuery (wirePrfMsg (skPrfOf sk) msg)) :=
    (onlyQueries_hQuery _ _).mpr (queryTag_wirePrfMsg _ _)
  refine le_trans (V_bind_le zSign _ _ ∅ (zSign * Wpot M_FTS 0) fun xT hxT => ?_) ?_
  · have hcT : ∀ q, 3 ≤ queryTag q → xT.2 q = none := fun q hq =>
      roRun_preserves_fresh (onlyQueries_precomputeT3M (skSeedOf sk)) (by omega) ∅ rfl xT hxT
    refine le_trans (V_bind_le zSign _ _ xT.2 (Wpot M_FTS 0) fun x hx => ?_) ?_
    · refine le_trans (V_bind_le zSign _ _ x.2 1 fun y _ => ?_) ?_
      · rcases y with ⟨res, c'⟩
        dsimp only
        split <;> simp only [V_pure, le_refl]
      · rw [mul_one]
        have hc : ∀ q, 3 ≤ queryTag q → x.2 q = none := fun q hq =>
          roRun_preserves_fresh hprfOnly (by unfold TAG_PRF_MSG; omega) xT.2 (hcT q hq) x hx
        exact V_loop_bound (skSeedOf sk) xT.1 _ msg M_FTS 0 x.2 MemoPR.empty 0 0 (loopInv_init _ _ _ hc) (by omega)
    · have hprfV : V zSign (hQuery (wirePrfMsg (skPrfOf sk) msg)) xT.2 ≤ zSign := by
        simpa only [pow_one] using V_of_compBlocks_le zSign one_le_zSign (hQuery (wirePrfMsg (skPrfOf sk) msg)) 1
          (fun h => by rw [compBlocks_hQuery, blocks_wirePrfMsg]) xT.2
      exact mul_le_mul' hprfV le_rfl
  · have hW0 : Wpot M_FTS 0 = ENNReal.ofReal (Ujt 0 / K_T3) := by unfold Wpot; rw [if_pos (by unfold JJ; omega)]
    have hKpos : 0 < K_T3 := K_T3_pos
    have hU0 : 0 ≤ Ujt 0 := le_trans zero_le_one (levelOK_all 0 (by unfold JJ; omega)).2
    have hcancel : K_T3 * (zrR * (Ujt 0 / K_T3)) = zrR * Ujt 0 := by field_simp
    calc V zSign (precomputeT3M (skSeedOf sk)) ∅ * (zSign * Wpot M_FTS 0)
        ≤ zSign ^ PRECOMP_T3_BLOCKS * (zSign * ENNReal.ofReal (Ujt 0 / K_T3)) := by
          rw [hW0]
          exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ PRECOMP_T3_BLOCKS
            (fun h => (compBlocks_precomputeT3M h (skSeedOf sk)).le) ∅) le_rfl
      _ ≤ ENNReal.ofReal K_T3 * (ENNReal.ofReal zrR * ENNReal.ofReal (Ujt 0 / K_T3)) :=
          mul_le_mul' zPreT3_le (mul_le_mul' zSign_le_zr le_rfl)
      _ = ENNReal.ofReal (K_T3 * (zrR * (Ujt 0 / K_T3))) := by
          rw [← ENNReal.ofReal_mul zrR_nonneg, ← ENNReal.ofReal_mul hKpos.le]
      _ = ENNReal.ofReal (zrR * Ujt 0) := by rw [hcancel]
      _ ≤ ENNReal.ofReal (2 ^ 16) := ENNReal.ofReal_le_ofReal final_num
      _ = (2 : ENNReal) ^ 16 := by rw [ENNReal.ofReal_pow (by norm_num)]; simp

end ShrincsGolfCandidate.Bgs4.Budgets
