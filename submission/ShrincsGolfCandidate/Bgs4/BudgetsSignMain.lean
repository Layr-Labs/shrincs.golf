import ShrincsGolfCandidate.Bgs4.BudgetsSignPot

/-!
# `S = 2,899 B` SIGN compression budget: assembly (EXT-11)

`V_signIdeal_le : V zSign (signIdeal (sk, msg)) ∅ ≤ 2^16` for every key and message, i.e.
`E_RO[2^(16 · N_sign / BUDGET_SIGN)] ≤ 2^16` for the memoized signer. The potential is
`Wpot j = Ujt j` (contracting regime, `j < JJ`, per-level check `LevelOK`) and `Ω · Λ_j^t` with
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

theorem failMass_decodeHMsgTarget_eq (targetFn : Nat → Nat)
    (ht : ∀ lf < htN 3, targetFn lf < HMSG_CARRY_T) :
    failMass (decodeHMsgTarget targetFn) = ENNReal.ofReal fmMsgR := by
  rw [failMass_decodeHMsgTarget targetFn ht, fmMsgR, ENNReal.ofReal_div_of_pos (by positivity)]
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
theorem trial_to_real (targetFn : Nat → Nat) (ht : ∀ lf < htN 3, targetFn lf < HMSG_CARRY_T)
    {W FB DB : ENNReal} {w fb db : ℝ} (cs cn cd : Nat) {CS CN CD : ℝ}
    (hw : W = ENNReal.ofReal w) (hfb : FB ≤ ENNReal.ofReal fb) (hdb : DB ≤ ENNReal.ofReal db)
    (hw0 : 0 ≤ w) (hfb0 : 0 ≤ fb) (hdb0 : 0 ≤ db)
    (hcs : (cs : ℝ) ≤ CS) (hcn : (cn : ℝ) ≤ CN) (hcd : (cd : ℝ) ≤ CD) :
    zSign * (failMass (decodeHMsgTarget targetFn) * W + posWeight * ((cs : ENNReal) * W + (cn : ENNReal) * FB +
      (cd : ENNReal) * DB)) ≤
      ENNReal.ofReal (zrR * (fmMsgR * w + pwR * (CS * w + CN * fb + CD * db))) := by
  have hCS : 0 ≤ CS := le_trans (Nat.cast_nonneg _) hcs
  have hCN : 0 ≤ CN := le_trans (Nat.cast_nonneg _) hcn
  have hCD : 0 ≤ CD := le_trans (Nat.cast_nonneg _) hcd
  have hcsE : (cs : ENNReal) ≤ ENNReal.ofReal CS := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcs
  have hcnE : (cn : ENNReal) ≤ ENNReal.ofReal CN := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcn
  have hcdE : (cd : ENNReal) ≤ ENNReal.ofReal CD := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcd
  calc zSign * (failMass (decodeHMsgTarget targetFn) * W + posWeight * ((cs : ENNReal) * W + (cn : ENNReal) * FB +
        (cd : ENNReal) * DB))
      ≤ ENNReal.ofReal zrR * (ENNReal.ofReal fmMsgR * ENNReal.ofReal w + ENNReal.ofReal pwR *
          (ENNReal.ofReal CS * ENNReal.ofReal w + ENNReal.ofReal CN * ENNReal.ofReal fb +
            ENNReal.ofReal CD * ENNReal.ofReal db)) := by
        rw [failMass_decodeHMsgTarget_eq targetFn ht, posWeight_eq, hw]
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

/-- The finite potential, indexed by counted path rejections. -/
noncomputable def Wpot (j : Nat) : ENNReal := ENNReal.ofReal (Ujt j)

theorem Wpot_ge_one (j : Nat) : 1 ≤ Wpot j := by
  by_cases hj : j ≤ REJ_CAP
  · rw [Wpot, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (levelOK_all j hj).2
  · have h : 27 < j := by simpa [REJ_CAP] using hj
    have hu : Ujt j = 1 := by
      unfold Ujt
      split <;> first | omega | rfl
    simp [Wpot, hu]

/-- At the cap a rejected attempt has no recursive continuation. -/
theorem V_loop_bound (skSeed : BitVec 128) (r0 : RVal) (msg : Message) (l3Cache : MerkleTree) :
    ∀ t i c m j, LoopInv r0 msg c m i j → i + t ≤ M_FTS → j ≤ REJ_CAP →
      V zSign (signTryLoopMemo skSeed r0 msg l3Cache t i m j) c ≤ Wpot j := by
  intro t
  induction t with
  | zero =>
    intro i c m j _ _ _
    simp only [signTryLoopMemo, V_pure]
    exact Wpot_ge_one j
  | succ t ih =>
    intro i c m j hinv hi hj
    refine le_trans (V_trial_step skSeed r0 msg l3Cache hSf_all t i j m c hinv hi hj Wpot
      (by norm_num [Wpot, REJ_CAP, Ujt])
      (fun c' m' j' h' hj' => ih (i + 1) c' m' j' h' (by omega) hj')) ?_
    rw [Finset.sum_add_distrib, sum_ite_skip]
    have hD := sum_ite_danger c m (zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot (j + 1)))
    have hcd : ((dangerSet c m).card : ℝ) ≤ 512 * j := by exact_mod_cast hinv.hdanger
    have hW : Wpot j = ENNReal.ofReal (Ujt j) := rfl
    have hW1 : Wpot (j + 1) ≤ ENNReal.ofReal (Ujt (j + 1)) := le_rfl
    have hU1 : 0 ≤ Ujt (j + 1) := by
      by_cases hj' : j + 1 ≤ REJ_CAP
      · exact le_trans zero_le_one (levelOK_all (j + 1) hj').2
      · have : j + 1 = 28 := by unfold REJ_CAP at *; omega
        rw [this]; norm_num [Ujt]
    have hFB : zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (Wpot (j + 1)) ≤
        ENNReal.ofReal (zFr * (a0R + b0R * Ujt (j + 1))) := by
      rw [ENNReal.ofReal_mul zFr_nonneg]
      exact mul_le_mul' zF_le ((HB_mono 0 D_LAYERS hW1).trans (HB0_le hU1))
    have hDB : zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot (j + 1)) ≤
        ENNReal.ofReal (zFr * (a2R + b2R * Ujt (j + 1))) := by
      rw [ENNReal.ofReal_mul zFr_nonneg]
      exact mul_le_mul' zF_le ((HB_mono 2 D_LAYERS hW1).trans (HB2_le hU1))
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
    calc zSign * (failMass (decodeHMsgTarget (l3CarryFn l3Cache)) * Wpot j + posWeight *
          ((((Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true)).card : ENNReal) * Wpot j +
            (((Finset.range POS_LIMIT).filter (fun pos => ¬ memoSkip m pos = true)).card : ENNReal) *
              (zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (Wpot (j + 1))) +
            ∑ pos ∈ Finset.range POS_LIMIT, (if pos ∈ dangerSet c m then
              zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot (j + 1)) else 0)))
        ≤ zSign * (failMass (decodeHMsgTarget (l3CarryFn l3Cache)) * Wpot j + posWeight *
          ((((Finset.range POS_LIMIT).filter (fun pos => memoSkip m pos = true)).card : ENNReal) * Wpot j +
            (((Finset.range POS_LIMIT).filter (fun pos => ¬ memoSkip m pos = true)).card : ENNReal) *
              (zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (Wpot (j + 1))) +
            ((dangerSet c m).card : ENNReal) * (zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (Wpot (j + 1))))) := by
          gcongr
      _ ≤ ENNReal.ofReal (zrR * (fmMsgR * Ujt j + pwR * (2 ^ 28 * (j : ℝ) * Ujt j +
            (POS_LIMIT : ℝ) * (zFr * (a0R + b0R * Ujt (j + 1))) +
            512 * (j : ℝ) * (zFr * (a2R + b2R * Ujt (j + 1)))))) :=
          trial_to_real (l3CarryFn l3Cache) (fun _ _ => auth38Carry_lt _) _ _ _ hW hFB hDB hU0
            (mul_nonneg zFr_nonneg (add_nonneg a0R_nonneg (mul_nonneg b0R_nonneg hU1)))
            (mul_nonneg zFr_nonneg (add_nonneg a2R_nonneg (mul_nonneg b2R_nonneg hU1))) hcs hcn hcd
      _ ≤ ENNReal.ofReal (Ujt j) := ENNReal.ofReal_le_ofReal (levelOK_all j hj).1
      _ = Wpot j := rfl
private theorem loopInv_init_l3 (r0 : RVal) (msg : Message) (c : RCache)
    (hc : ∀ q, ¬ (queryTag q < 2 ∨ queryTag q = TAG_PRF_MSG) → c q = none) :
    LoopInv r0 msg c MemoPR.empty 0 0 where
  hmsg k _ _ := hc _ (by rw [queryTag_wireHMsg]; decide)
  hskip pos _ l _ _ q hq hne := absurd (hc q (by rw [queryTag_of_covL hq]; decide)) hne
  hdanger := by
    have : dangerSet c MemoPR.empty = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun pos hmem => ?_
      obtain ⟨_, _, l, _, q, hq, hne⟩ := mem_dangerSet.mp hmem
      exact hne (hc q (by rw [queryTag_of_covL hq]; decide))
    rw [this]; simp
  hmemo := by simp [MemoPR.empty]

theorem final_num : zL3r * Ujt 0 ≤ 2 ^ 16 := by
  simp only [Ujt, zL3r]; norm_num

/-- **SIGN exponential moment (memoized path rejection + upfront L3 cache)**:
    `E_RO[2^(16 N_sign / BUDGET_SIGN)] ≤ 2^16`. -/
theorem V_signIdeal_le (sk : SecretKey) (msg : Message) :
    V zSign (signIdeal (sk, msg)) ∅ ≤ (2 : ENNReal) ^ 16 := by
  unfold signIdeal
  dsimp only
  have hprfOnly : OnlyQueries (fun q => queryTag q < 2 ∨ queryTag q = TAG_PRF_MSG)
      (hQuery (wirePrfMsg (skPrfOf sk) msg)) :=
    (onlyQueries_hQuery _ _).mpr (Or.inr (queryTag_wirePrfMsg _ _))
  have hl3Only : OnlyQueries (fun q => queryTag q < 2 ∨ queryTag q = TAG_PRF_MSG)
      (buildL3CacheM (skSeedOf sk)) :=
    onlyQueries_mono (fun _ h => Or.inl h) (onlyQueries_buildL3CacheM (skSeedOf sk))
  refine le_trans (V_bind_le zSign _ _ ∅ (zSign ^ KEYGEN_PAD_BLOCKS * Wpot 0) fun x hx => ?_) ?_
  · have hcx : ∀ q, ¬ (queryTag q < 2 ∨ queryTag q = TAG_PRF_MSG) → x.2 q = none :=
      fun q hq => roRun_preserves_fresh hprfOnly hq ∅ rfl x hx
    refine le_trans (V_bind_le zSign _ _ x.2 (Wpot 0) fun y hy => ?_) ?_
    · refine le_trans (V_bind_le zSign _ _ y.2 1 fun z _ => ?_) ?_
      · rcases z with ⟨res, c'⟩
        dsimp only
        split <;> simp only [V_pure, le_refl]
      · rw [mul_one]
        have hcy : ∀ q, ¬ (queryTag q < 2 ∨ queryTag q = TAG_PRF_MSG) → y.2 q = none :=
          fun q hq => roRun_preserves_fresh hl3Only hq x.2 (hcx q hq) y hy
        exact V_loop_bound (skSeedOf sk) _ msg y.1 M_FTS 0 y.2 MemoPR.empty 0
          (loopInv_init_l3 _ _ _ hcy) (by omega) (by unfold REJ_CAP; omega)
    · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ KEYGEN_PAD_BLOCKS
        (fun h => (compBlocks_buildL3CacheM h (skSeedOf sk)).le) x.2) le_rfl
  · have hW0 : Wpot 0 = ENNReal.ofReal (Ujt 0) := rfl
    calc V zSign (hQuery (wirePrfMsg (skPrfOf sk) msg)) ∅ * (zSign ^ KEYGEN_PAD_BLOCKS * Wpot 0)
        ≤ zSign ^ 1 * (zSign ^ KEYGEN_PAD_BLOCKS * ENNReal.ofReal (Ujt 0)) := by
          rw [hW0]
          exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ 1
            (fun h => by rw [compBlocks_hQuery, blocks_wirePrfMsg]) ∅) le_rfl
      _ = zSign ^ (1 + KEYGEN_PAD_BLOCKS) * ENNReal.ofReal (Ujt 0) := by rw [← mul_assoc, ← pow_add]
      _ ≤ ENNReal.ofReal zL3r * ENNReal.ofReal (Ujt 0) := mul_le_mul' zL3_le le_rfl
      _ = ENNReal.ofReal (zL3r * Ujt 0) := (ENNReal.ofReal_mul zL3r_nonneg).symm
      _ ≤ ENNReal.ofReal (2 ^ 16) := ENNReal.ofReal_le_ofReal final_num
      _ = (2 : ENNReal) ^ 16 := by rw [ENNReal.ofReal_pow (by norm_num)]; simp

end ShrincsGolfCandidate.Bgs4.Budgets
