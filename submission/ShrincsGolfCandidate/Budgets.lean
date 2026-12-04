import ShrincsGolfCandidate.Completeness

/-!
# Compression Budgets & Verification Compression Limit

Proves `Submission.VerificationCompressionLimit` and `Submission.CompressionBudgets` for any
submission with `sizes = Params.sizes` whose deterministic compression counts satisfy
`CompressionRefines`:
1. Verification: deterministic `≤ 3,314`, and `5024 * 3314 = 16,649,536 ≤ 18,190,094 = 4121 * 4414`.
2. Keygen: deterministic `≤ 188,031 ≤ 395,263 = BUDGET_KEYGEN`, so `E[2^(16 * N / B)] ≤ 2^16`.
3. Sign: `N ≤ BASE_SIGN_BLOCKS (3,382,450) + canonicalPowSteps + ∑ l < 5, canonicalWotsSteps`.
   Let `c = 2^(16 / BUDGET_SIGN) ≤ 1 + 3/10^6`. Conditioning first on domains `≠ 5` (so the 5
   layers' WOTS queries are disjoint and bounded by `A_w^5` with `A_w = 1002/1000`), then on
   domains `≠ 4` (so the PoW search is bounded by `A_pow = 17/10`), gives:
   `E[c^N] ≤ 2^15 * (17/10) * (1002/1000)^5 = 56,264.9... ≤ 65,536 = 2^16`.
-/

namespace ShrincsGolfCandidate.Budgets

open ShrincsGolf OracleComp OracleComp.EvalDist ShrincsGolfCandidate.Params
  ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec ShrincsGolfCandidate.SpecCounts
  ShrincsGolfCandidate.FiniteTable ShrincsGolfCandidate.Completeness

/-- Compression-count refinement contract connecting a `Submission` to `specProgram`. -/
def CompressionRefines (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  let sub : Submission := ⟨Params.sizes, layout, image⟩
  ∀ (hash : Hash) (p : Program) (input : Input Params.sizes p),
    (evalWithAnswerFn hash (sub.run p input)).compressions ≤
      evalBlocks hash (specProgram p input)

private theorem expectedValue_bind_le {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
    (g : β → ENNReal) (C : ENNReal)
    (h : ∀ x, expectedValue (my x) g ≤ C) :
    expectedValue (mx >>= my) g ≤ C := by
  rw [expectedValue_def]
  simp_rw [probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  calc ∑' x, ∑' y, (Pr[= x | mx] * Pr[= y | my x]) * g y
      = ∑' x, Pr[= x | mx] * ∑' y, Pr[= y | my x] * g y := by
        congr 1; funext x
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left]
    _ = ∑' x, Pr[= x | mx] * expectedValue (my x) g := by
        simp_rw [expectedValue_def]
    _ ≤ ∑' x, Pr[= x | mx] * C := ENNReal.tsum_le_tsum fun x => mul_le_mul_right (h x) _
    _ = (∑' x, Pr[= x | mx]) * C := ENNReal.tsum_mul_right
    _ ≤ 1 * C := mul_le_mul_left tsum_probOutput_le_one C
    _ = C := one_mul C

private theorem evalBlocks_map {α β : Type} (hash : Hash) (f : α → β) (mx : OracleComp HashSpec α) :
    evalBlocks hash (f <$> mx) = evalBlocks hash mx := by
  rw [map_eq_bind_pure_comp, evalBlocks_bind]
  simp only [Function.comp_def, evalBlocks_pure, Nat.add_zero]

private theorem grindSteps_eq_go (M : Nat) (p : Nat → Bool) :
    grindSteps M p = grindStepsGo p M 0 := rfl

private theorem grindSteps_congr (M : Nat) {p1 p2 : Nat → Bool}
    (h : ∀ c < M, p1 c = p2 c) :
    grindSteps M p1 = grindSteps M p2 := by
  have hgo : ∀ (rem start : Nat), (∀ c, start ≤ c → c < start + rem → p1 c = p2 c) →
      grindStepsGo p1 rem start = grindStepsGo p2 rem start := by
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro start hs
      have h0 : p1 start = p2 start := hs start (le_refl _) (by omega)
      simp only [grindStepsGo, h0]
      rw [ih (start + 1) (fun c hc1 hc2 => hs c (by omega) (by omega))]
  exact hgo M 0 (fun c _ hc => h c (by omega))

/-! ### Verification compression limit (universal, deterministic) -/

theorem verificationCompressionLimit {layout : Layout} {image : Program → Riscv.Image}
    (cref : CompressionRefines layout image) :
    (Submission.mk Params.sizes layout image).VerificationCompressionLimit := by
  intro hash input
  rcases input with ⟨msg, pk, sigBytes⟩
  have h1 : (evalWithAnswerFn hash
      ((Submission.mk Params.sizes layout image).run .verify (msg, pk, sigBytes))).compressions ≤
      evalBlocks hash (specProgram .verify (msg, pk, sigBytes)) :=
    cref hash .verify (msg, pk, sigBytes)
  have h2 : evalBlocks hash (specProgram .verify (msg, pk, sigBytes)) =
      evalBlocks hash (verifySpec msg pk (decodeSig sigBytes)) := by
    change evalBlocks hash ((fun ok => if ok = true then some () else none) <$>
      verifySpec msg pk (decodeSig sigBytes)) = _
    rw [evalBlocks_map]
  have h3 : evalBlocks hash (verifySpec msg pk (decodeSig sigBytes)) ≤ VERIFY_MAX_BLOCKS :=
    evalBlocks_verifySpec_le hash msg pk (decodeSig sigBytes)
  have hle : (evalWithAnswerFn hash
      ((Submission.mk Params.sizes layout image).run .verify (msg, pk, sigBytes))).compressions ≤
      VERIFY_MAX_BLOCKS := le_trans (h2 ▸ h1) h3
  calc VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR *
        (evalWithAnswerFn hash
          ((Submission.mk Params.sizes layout image).run .verify (msg, pk, sigBytes))).compressions
      ≤ VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_BLOCKS :=
        Nat.mul_le_mul_left _ hle
    _ ≤ VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * Params.sizes.signature :=
        verifyMaxBlocks_satisfies_limit

/-! ### Helper lemmas for `qWotsDigest` layer field and `Submission.honest` charges -/

theorem hdrF1_qWotsDigest (layer tree leaf ctr : Nat) (root : Node) (hl : layer < 256) :
    hdrF1 (queryWord (qWotsDigest layer tree leaf ctr root) 0) = layer := by
  unfold qWotsDigest query1
  rw [queryWord_queryOfWords (i := ⟨0, by decide⟩)]
  change hdrF1 (hdr0 5 layer leaf ctr) = layer
  rw [hdrF1_hdr0, Nat.mod_eq_of_lt hl]

theorem honest_keygen_compressions_le {layout : Layout} {image : Program → Riscv.Image}
    (cref : CompressionRefines layout image) (hash : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).honest sk msg)).compressions .keygen ≤
      KEYGEN_BLOCKS := by
  have hk := cref hash .keygen sk
  have hkg : evalBlocks hash (specProgram .keygen sk) = KEYGEN_BLOCKS := by
    change evalBlocks hash (some <$> keygenSpec sk) = _
    rw [evalBlocks_map, evalBlocks_keygenSpec]
  have hrun_eq :
      (evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).honest sk msg)).compressions .keygen =
      (evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).run .keygen sk)).compressions := by
    unfold Submission.honest
    rw [evalWithAnswerFn_bind]
    generalize hkg_run : evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).run .keygen sk) = kgr
    cases hko : kgr.output with
    | none => simp [evalWithAnswerFn_pure]
    | some pk =>
      rw [evalWithAnswerFn_bind]
      generalize hsg_run : evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).run .sign (sk, msg)) = sgr
      cases hso : sgr.output with
      | none => simp [evalWithAnswerFn_pure]
      | some sig =>
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        simp
  rw [hrun_eq]
  exact le_trans hk (le_of_eq hkg)

theorem honest_sign_compressions_le {layout : Layout} {image : Program → Riscv.Image}
    (cref : CompressionRefines layout image) (hash : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).honest sk msg)).compressions .sign ≤
      evalBlocks hash (signSpec sk msg) := by
  have hs := cref hash .sign (sk, msg)
  have hsg : evalBlocks hash (specProgram .sign (sk, msg)) = evalBlocks hash (signSpec sk msg) := by
    change evalBlocks hash (Option.map encodeSig <$> signSpec sk msg) = _
    rw [evalBlocks_map]
  have hrun_le :
      (evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).honest sk msg)).compressions .sign ≤
      (evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).run .sign (sk, msg))).compressions := by
    unfold Submission.honest
    rw [evalWithAnswerFn_bind]
    generalize hkg_run : evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).run .keygen sk) = kgr
    cases hko : kgr.output with
    | none => simp [evalWithAnswerFn_pure]
    | some pk =>
      rw [evalWithAnswerFn_bind]
      generalize hsg_run : evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).run .sign (sk, msg)) = sgr
      cases hso : sgr.output with
      | none => simp [evalWithAnswerFn_pure]
      | some sig =>
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        simp
  exact le_trans hrun_le (le_trans hs (le_of_eq hsg))

/-! ### Exact numeric MGF constants and inequalities -/

noncomputable def signStepBase : ENNReal :=
  (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / (BUDGET_SIGN : ℝ))

noncomputable def powMgfBound : ENNReal := ENNReal.ofReal (17 / 10)
noncomputable def wotsMgfBound : ENNReal := ENNReal.ofReal (1002 / 1000)

theorem sign_moment_eq_pow (n : Nat) :
    (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / (BUDGET_SIGN : ℝ)) =
      signStepBase ^ n := by
  unfold signStepBase
  rw [mul_div_right_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]

theorem signStepBase_le : signStepBase ≤ ENNReal.ofReal (1 + 3 / 10 ^ 6) := by
  unfold signStepBase
  have hr : (2 : ℝ) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / (BUDGET_SIGN : ℝ)) ≤ 1 + 3 / 10 ^ 6 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    set x : ℝ := Real.log 2 * ((COMPRESSION_TAIL_PARAMETER : ℝ) / (BUDGET_SIGN : ℝ))
    have hln := Real.log_two_lt_d9
    have hx_pos : 0 < x := by
      dsimp [x, COMPRESSION_TAIL_PARAMETER, BUDGET_SIGN]
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hx_lt : x < 2962 / 10 ^ 9 := by
      dsimp [x, COMPRESSION_TAIL_PARAMETER, BUDGET_SIGN]
      linarith
    have h1mx_pos : 0 < 1 - x := by linarith
    have hexp_neg : 1 - x ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x); linarith
    rw [Real.exp_neg] at hexp_neg
    have hexp_le_inv : Real.exp x ≤ (1 - x)⁻¹ := by
      have hpos : 0 < Real.exp x := Real.exp_pos x
      have hmul : (1 - x) * Real.exp x ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hexp_neg (le_of_lt hpos)
        rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at this
      rw [← one_div]
      exact (le_div_iff₀ h1mx_pos).mpr (by simpa [mul_comm] using hmul)
    have hinv_le : (1 - x)⁻¹ ≤ 1 + 3 / 10 ^ 6 := by
      rw [inv_le_comm₀ h1mx_pos (by norm_num)]
      have : (1 + 3 / (10 : ℝ) ^ 6)⁻¹ ≤ 1 - 2962 / 10 ^ 9 := by norm_num
      linarith
    exact le_trans hexp_le_inv hinv_le
  have heq : (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / (BUDGET_SIGN : ℝ)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / (BUDGET_SIGN : ℝ))) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hr

theorem baseSignBlocks_mgf_le : signStepBase ^ BASE_SIGN_BLOCKS ≤ (2 : ENNReal) ^ 15 := by
  rw [← sign_moment_eq_pow]
  have hexp : (COMPRESSION_TAIL_PARAMETER : ℝ) * (BASE_SIGN_BLOCKS : ℝ) / (BUDGET_SIGN : ℝ) ≤ (15 : ℝ) := by
    dsimp [COMPRESSION_TAIL_PARAMETER, BASE_SIGN_BLOCKS, BUDGET_SIGN]
    norm_num
  calc (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (BASE_SIGN_BLOCKS : ℝ) / (BUDGET_SIGN : ℝ))
      ≤ (2 : ENNReal) ^ (15 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 : ENNReal) ^ (15 : Nat) := by rw [← ENNReal.rpow_natCast]; norm_num

theorem powMgfBound_fixpoint :
    signStepBase * ((1 : ENNReal) / 2 ^ POW_BITS + ((1 : ENNReal) - 1 / 2 ^ POW_BITS) * powMgfBound) ≤
      powMgfBound := by
  have hp : (1 : ENNReal) / 2 ^ POW_BITS = ENNReal.ofReal (1 / (2 : ℝ) ^ 17) := by
    dsimp [POW_BITS]
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  have h1mp : (1 : ENNReal) - ENNReal.ofReal (1 / (2 : ℝ) ^ 17) = ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ 17) := by
    rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
  rw [hp, h1mp]
  unfold powMgfBound
  calc signStepBase * (ENNReal.ofReal (1 / (2 : ℝ) ^ 17) + ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ 17) * ENNReal.ofReal (17 / 10))
      ≤ ENNReal.ofReal (1 + 3 / 10 ^ 6) *
          (ENNReal.ofReal (1 / (2 : ℝ) ^ 17) + ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ 17) * ENNReal.ofReal (17 / 10)) := by
        gcongr; exact signStepBase_le
    _ = ENNReal.ofReal ((1 + 3 / 10 ^ 6) * (1 / (2 : ℝ) ^ 17 + (1 - 1 / (2 : ℝ) ^ 17) * (17 / 10))) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal (17 / 10) := ENNReal.ofReal_le_ofReal (by norm_num)

theorem wotsMgfBound_fixpoint :
    signStepBase * ((1 : ENNReal) / 431 + ((1 : ENNReal) - 1 / 431) * wotsMgfBound) ≤
      wotsMgfBound := by
  have hp : (1 : ENNReal) / 431 = ENNReal.ofReal (1 / (431 : ℝ)) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h1mp : (1 : ENNReal) - ENNReal.ofReal (1 / (431 : ℝ)) = ENNReal.ofReal (1 - 1 / (431 : ℝ)) := by
    rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
  rw [hp, h1mp]
  unfold wotsMgfBound
  calc signStepBase * (ENNReal.ofReal (1 / (431 : ℝ)) + ENNReal.ofReal (1 - 1 / (431 : ℝ)) * ENNReal.ofReal (1002 / 1000))
      ≤ ENNReal.ofReal (1 + 3 / 10 ^ 6) *
          (ENNReal.ofReal (1 / (431 : ℝ)) + ENNReal.ofReal (1 - 1 / (431 : ℝ)) * ENNReal.ofReal (1002 / 1000)) := by
        gcongr; exact signStepBase_le
    _ = ENNReal.ofReal ((1 + 3 / 10 ^ 6) * (1 / (431 : ℝ) + (1 - 1 / (431 : ℝ)) * (1002 / 1000))) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal (1002 / 1000) := ENNReal.ofReal_le_ofReal (by norm_num)

theorem mgf_product_le :
    (2 : ENNReal) ^ 15 * powMgfBound * wotsMgfBound ^ HT_LAYERS ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  unfold powMgfBound wotsMgfBound
  dsimp [HT_LAYERS, COMPRESSION_TAIL_PARAMETER]
  have h15 : (2 : ENNReal) ^ 15 = ENNReal.ofReal ((2 : ℝ) ^ 15) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have h16 : (2 : ENNReal) ^ 16 = ENNReal.ofReal ((2 : ℝ) ^ 16) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [h15, h16, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! ### 5-layer WOTS MGF bound over domain-5 table -/

private theorem canonicalPowSteps_congr_outside5 {h1 h2 : Hash} (hag : AgreesOutside5 h1 h2)
    (sk : SecretKey) (msg : Message) :
    canonicalPowSteps h1 sk msg = canonicalPowSteps h2 sk msg := by
  unfold canonicalPowSteps
  dsimp only
  have hag45 : AgreesOutside45 h1 h2 := fun q _ h5 => hag q h5
  rw [canonicalXmssRoot_congr_outside45 hag45 sk 4 0,
      hag (qPrfMsg sk msg) (by simp),
      hag (qPrehash (canonicalXmssRoot h2 sk 4 0) msg) (by simp)]
  refine grindSteps_congr POW_MAX_CTR fun ctr _ => ?_
  rw [hag (qMsgDigest ctr _ _) (by simp)]

attribute [local irreducible] qMsgDigest qWotsDigest allDom4Queries allDom5Queries grindStepsGo grindSteps signStepBase

private theorem avgTable_wots_layers_mgf_le
    (pos : Nat) (_hpos : pos < 2 ^ HT_HEIGHT)
    (child : Nat → Node) :
    ∀ (rem l : Nat) (D5 : Finset Query),
      l + rem ≤ HT_LAYERS →
      (∀ q ∈ D5, queryDomain q = 5 ∧ l ≤ hdrF1 (queryWord q 0)) →
      (∀ k, l ≤ k → k < l + rem → ∀ ctr < WOTS_MAX_CTR,
        qWotsDigest k (layerTree pos k) (layerLeaf pos k) ctr (child k) ∈ D5) →
      avgTable D5 (fun g5 =>
        ∏ i ∈ Finset.Ico l (l + rem),
          signStepBase ^ grindSteps WOTS_MAX_CTR (fun ctr =>
            decide (wotsDigitSum (hashLoNode (extend D5 ∅ g5
              (qWotsDigest i (layerTree pos i) (layerLeaf pos i) ctr (child i)))) = WOTS_TARGET))) ≤
      wotsMgfBound ^ rem := by
  intro rem
  induction rem with
  | zero =>
    intro l D5 _ _ _
    simp [avgTable_const]
  | succ rem ih =>
    intro l D5 hle hD5 hmem
    have hl256 : l < 256 := by dsimp [HT_LAYERS] at hle; omega
    let Pl : Query → Prop := fun q => hdrF1 (queryWord q 0) = l
    rw [avgTable_split D5 Pl]
    -- Rewrite the product for each (g_rest, g_l)
    have hsplit_eq : ∀ (g_rest : {q // q ∈ D5.filter fun q => ¬ Pl q} → BitVec 256)
        (g_l : {q // q ∈ D5.filter Pl} → BitVec 256),
        (∏ i ∈ Finset.Ico l (l + (rem + 1)),
          signStepBase ^ grindSteps WOTS_MAX_CTR (fun ctr =>
            decide (wotsDigitSum (hashLoNode (extend D5 ∅ (mergeTable D5 Pl g_l g_rest)
              (qWotsDigest i (layerTree pos i) (layerLeaf pos i) ctr (child i)))) = WOTS_TARGET))) =
        (∏ i ∈ Finset.Ico (l + 1) (l + 1 + rem),
          signStepBase ^ grindSteps WOTS_MAX_CTR (fun ctr =>
            decide (wotsDigitSum (hashLoNode (extend (D5.filter fun q => ¬ Pl q) ∅ g_rest
              (qWotsDigest i (layerTree pos i) (layerLeaf pos i) ctr (child i)))) = WOTS_TARGET))) *
        (signStepBase ^ grindSteps WOTS_MAX_CTR (fun ctr =>
          decide (wotsDigitSum (hashLoNode (extend (D5.filter Pl) ∅ g_l
            (qWotsDigest l (layerTree pos l) (layerLeaf pos l) ctr (child l)))) = WOTS_TARGET))) := by
      intro g_rest g_l
      have hico : Finset.Ico l (l + (rem + 1)) = insert l (Finset.Ico (l + 1) (l + 1 + rem)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.prod_insert (by simp), mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp only [Finset.mem_Ico] at hi
        have hi256 : i < 256 := by dsimp [HT_LAYERS] at hle; omega
        apply congrArg (signStepBase ^ ·)
        refine grindSteps_congr WOTS_MAX_CTR fun c hc => ?_
        have hqi : qWotsDigest i (layerTree pos i) (layerLeaf pos i) c (child i) ∈ D5 :=
          hmem i (by omega) (by omega) c hc
        have hnp : ¬ Pl (qWotsDigest i (layerTree pos i) (layerLeaf pos i) c (child i)) := by
          dsimp only [Pl]; rw [hdrF1_qWotsDigest i _ _ _ _ hi256]; omega
        have hqiF : qWotsDigest i (layerTree pos i) (layerLeaf pos i) c (child i) ∈ D5.filter (fun q => ¬ Pl q) :=
          Finset.mem_filter.mpr ⟨hqi, hnp⟩
        have hval : extend D5 ∅ (mergeTable D5 Pl g_l g_rest)
            (qWotsDigest i (layerTree pos i) (layerLeaf pos i) c (child i)) =
            extend (D5.filter fun q => ¬ Pl q) ∅ g_rest
              (qWotsDigest i (layerTree pos i) (layerLeaf pos i) c (child i)) := by
          rw [extend_empty_mem D5 _ hqi, extend_empty_mem _ _ hqiF]
          simp [mergeTable, hnp]
        rw [hval]
      · apply congrArg (signStepBase ^ ·)
        refine grindSteps_congr WOTS_MAX_CTR fun c hc => ?_
        have hql : qWotsDigest l (layerTree pos l) (layerLeaf pos l) c (child l) ∈ D5 :=
          hmem l (le_refl l) (by omega) c hc
        have hp : Pl (qWotsDigest l (layerTree pos l) (layerLeaf pos l) c (child l)) := by
          dsimp only [Pl]; exact hdrF1_qWotsDigest l _ _ _ _ hl256
        have hqlF : qWotsDigest l (layerTree pos l) (layerLeaf pos l) c (child l) ∈ D5.filter Pl :=
          Finset.mem_filter.mpr ⟨hql, hp⟩
        have hval : extend D5 ∅ (mergeTable D5 Pl g_l g_rest)
            (qWotsDigest l (layerTree pos l) (layerLeaf pos l) c (child l)) =
            extend (D5.filter Pl) ∅ g_l
              (qWotsDigest l (layerTree pos l) (layerLeaf pos l) c (child l)) := by
          rw [extend_empty_mem D5 _ hql, extend_empty_mem _ _ hqlF]
          simp [mergeTable, hp]
        rw [hval]
    simp_rw [hsplit_eq, avgTable_mul_left]
    have hlayer_l :
        avgTable (D5.filter Pl) (fun g_l =>
          signStepBase ^ grindSteps WOTS_MAX_CTR (fun ctr =>
            decide (wotsDigitSum (hashLoNode (extend (D5.filter Pl) ∅ g_l
              (qWotsDigest l (layerTree pos l) (layerLeaf pos l) ctr (child l)))) = WOTS_TARGET))) ≤
        wotsMgfBound := by
      simp_rw [grindSteps_eq_go]
      exact avgTable_grindSteps_mgf_le
        (fun v => decide (wotsDigitSum (hashLoNode v) = WOTS_TARGET))
        (1 / 431) signStepBase wotsMgfBound
        (by rw [one_div]; exact ENNReal.inv_le_one.mpr (by norm_num))
        (by unfold wotsMgfBound; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
        wotsHash_prob_ge
        wotsMgfBound_fixpoint
        WOTS_MAX_CTR (D5.filter Pl)
        (fun ctr => qWotsDigest l (layerTree pos l) (layerLeaf pos l) ctr (child l)) 0
        (fun i hi => by
          rw [Nat.zero_add]
          exact Finset.mem_filter.mpr ⟨hmem l (le_refl l) (by omega) i hi,
            hdrF1_qWotsDigest l _ _ _ _ hl256⟩)
        (fun i hi j hj heq => qWotsDigest_inj_ctr _ _ _ _ hi hj (by simpa only [Nat.zero_add] using heq))
    have hrest_le :
        avgTable (D5.filter fun q => ¬ Pl q) (fun g_rest =>
          (∏ i ∈ Finset.Ico (l + 1) (l + 1 + rem),
            signStepBase ^ grindSteps WOTS_MAX_CTR (fun ctr =>
              decide (wotsDigitSum (hashLoNode (extend (D5.filter fun q => ¬ Pl q) ∅ g_rest
                (qWotsDigest i (layerTree pos i) (layerLeaf pos i) ctr (child i)))) = WOTS_TARGET))) *
          avgTable (D5.filter Pl) (fun g_l =>
            signStepBase ^ grindSteps WOTS_MAX_CTR (fun ctr =>
              decide (wotsDigitSum (hashLoNode (extend (D5.filter Pl) ∅ g_l
                (qWotsDigest l (layerTree pos l) (layerLeaf pos l) ctr (child l)))) = WOTS_TARGET)))) ≤
        wotsMgfBound ^ rem * wotsMgfBound := by
      calc avgTable (D5.filter fun q => ¬ Pl q) _
          ≤ avgTable (D5.filter fun q => ¬ Pl q) (fun g_rest =>
              (∏ i ∈ Finset.Ico (l + 1) (l + 1 + rem),
                signStepBase ^ grindSteps WOTS_MAX_CTR (fun ctr =>
                  decide (wotsDigitSum (hashLoNode (extend (D5.filter fun q => ¬ Pl q) ∅ g_rest
                    (qWotsDigest i (layerTree pos i) (layerLeaf pos i) ctr (child i)))) = WOTS_TARGET))) *
              wotsMgfBound) := by
            refine avgTable_mono _ fun g_rest => ?_
            exact mul_le_mul_right hlayer_l _
        _ = avgTable (D5.filter fun q => ¬ Pl q) (fun g_rest =>
              ∏ i ∈ Finset.Ico (l + 1) (l + 1 + rem),
                signStepBase ^ grindSteps WOTS_MAX_CTR (fun ctr =>
                  decide (wotsDigitSum (hashLoNode (extend (D5.filter fun q => ¬ Pl q) ∅ g_rest
                    (qWotsDigest i (layerTree pos i) (layerLeaf pos i) ctr (child i)))) = WOTS_TARGET))) *
              wotsMgfBound := by
            simp_rw [mul_comm _ wotsMgfBound, avgTable_mul_left]
        _ ≤ wotsMgfBound ^ rem * wotsMgfBound := by
            gcongr
            exact ih (l + 1) (D5.filter fun q => ¬ Pl q) (by omega)
              (fun q hq => by
                rcases Finset.mem_filter.mp hq with ⟨hq5, hnp⟩
                have ⟨hd, hge⟩ := hD5 q hq5
                dsimp only [Pl] at hnp
                exact ⟨hd, by omega⟩)
              (fun k hk1 hk2 ctr hctr => by
                have hk256 : k < 256 := by dsimp [HT_LAYERS] at hle; omega
                refine Finset.mem_filter.mpr ⟨hmem k (by omega) (by omega) ctr hctr, ?_⟩
                dsimp only [Pl]
                rw [hdrF1_qWotsDigest k _ _ _ _ hk256]
                omega)
    simpa only [pow_succ] using hrest_le

/-! ### Main Compression Budgets Theorem -/

theorem compressionBudgets {layout : Layout} {image : Program → Riscv.Image}
    (cref : CompressionRefines layout image) :
    (Submission.mk Params.sizes layout image).CompressionBudgets := by
  classical
  intro sk program budget hbud
  let sub : Submission := ⟨Params.sizes, layout, image⟩
  cases program with
  | verify =>
    simp [Program.budget] at hbud
  | keygen =>
    have hbe : budget = BUDGET_KEYGEN := by simpa [Program.budget] using hbud.symm
    subst hbe
    refine expectedValue_bind_le _ _ _ _ fun msg => ?_
    let D := footprintH (sub.honest sk msg)
    rw [expectedValue_withRandomOracle_eq_avgTable (sub.honest sk msg) D (Finset.Subset.refl _)]
    refine le_trans (avgTable_mono _ fun g => ?_) (by rw [avgTable_const])
    have hle : (evalWithAnswerFn (extend D ∅ g) (sub.honest sk msg)).compressions .keygen ≤
        BUDGET_KEYGEN := by
      have h1 : (evalWithAnswerFn (extend D ∅ g) (sub.honest sk msg)).compressions .keygen ≤ KEYGEN_BLOCKS :=
        honest_keygen_compressions_le cref (extend D ∅ g) sk msg
      dsimp [KEYGEN_BLOCKS, BUDGET_KEYGEN] at h1 ⊢
      omega
    have hexp : (COMPRESSION_TAIL_PARAMETER : ℝ) *
        ((evalWithAnswerFn (extend D ∅ g) (sub.honest sk msg)).compressions .keygen : ℝ) /
        (BUDGET_KEYGEN : ℝ) ≤ (COMPRESSION_TAIL_PARAMETER : ℝ) := by
      have hleR : ((evalWithAnswerFn (extend D ∅ g) (sub.honest sk msg)).compressions .keygen : ℝ) ≤
          (BUDGET_KEYGEN : ℝ) := by exact_mod_cast hle
      have hbpos : (0 : ℝ) < (BUDGET_KEYGEN : ℝ) := by dsimp [BUDGET_KEYGEN]; positivity
      rw [div_le_iff₀ hbpos]
      have hc0 : (0 : ℝ) ≤ (COMPRESSION_TAIL_PARAMETER : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left hleR hc0
    calc (2 : ENNReal) ^
          ((COMPRESSION_TAIL_PARAMETER : ℝ) *
            ((evalWithAnswerFn (extend D ∅ g) (sub.honest sk msg)).compressions .keygen : ℝ) /
            (BUDGET_KEYGEN : ℝ))
        ≤ (2 : ENNReal) ^ (COMPRESSION_TAIL_PARAMETER : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := ENNReal.rpow_natCast 2 _
  | sign =>
    have hbe : budget = BUDGET_SIGN := by simpa [Program.budget] using hbud.symm
    subst hbe
    refine expectedValue_bind_le _ _ _ _ fun msg => ?_
    let D : Finset Query := footprintH (sub.honest sk msg) ∪ allDom4Queries ∪ allDom5Queries
    have hD : footprintH (sub.honest sk msg) ⊆ D := fun q hq =>
      Finset.mem_union_left _ (Finset.mem_union_left _ hq)
    rw [expectedValue_withRandomOracle_eq_avgTable (sub.honest sk msg) D hD]
    -- Convert to powers of `signStepBase` and apply deterministic upper bound
    have hpoint1 : ∀ g,
        (2 : ENNReal) ^
          ((COMPRESSION_TAIL_PARAMETER : ℝ) *
            ((evalWithAnswerFn (extend D ∅ g) (sub.honest sk msg)).compressions .sign : ℝ) /
            (BUDGET_SIGN : ℝ)) ≤
        signStepBase ^ BASE_SIGN_BLOCKS *
          signStepBase ^ canonicalPowSteps (extend D ∅ g) sk msg *
          ∏ l : Fin HT_LAYERS, signStepBase ^ canonicalWotsSteps (extend D ∅ g) sk (signPos (extend D ∅ g) sk msg) l.val := by
      intro g
      rw [sign_moment_eq_pow]
      have h1 : (evalWithAnswerFn (extend D ∅ g) (sub.honest sk msg)).compressions .sign ≤
          BASE_SIGN_BLOCKS + canonicalPowSteps (extend D ∅ g) sk msg +
            ∑ l : Fin HT_LAYERS, canonicalWotsSteps (extend D ∅ g) sk (signPos (extend D ∅ g) sk msg) l.val :=
        le_trans (honest_sign_compressions_le cref (extend D ∅ g) sk msg)
          (evalBlocks_signSpec_le (extend D ∅ g) sk msg)
      have hc1 : (1 : ENNReal) ≤ signStepBase := by
        unfold signStepBase
        have := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ENNReal) ≤ 2)
          (by positivity : (0 : ℝ) ≤ (COMPRESSION_TAIL_PARAMETER : ℝ) / (BUDGET_SIGN : ℝ))
        simpa using this
      calc signStepBase ^ (evalWithAnswerFn (extend D ∅ g) (sub.honest sk msg)).compressions .sign
          ≤ signStepBase ^ (BASE_SIGN_BLOCKS + canonicalPowSteps (extend D ∅ g) sk msg +
              ∑ l : Fin HT_LAYERS, canonicalWotsSteps (extend D ∅ g) sk (signPos (extend D ∅ g) sk msg) l.val) :=
            pow_le_pow_right₀ hc1 h1
        _ = signStepBase ^ BASE_SIGN_BLOCKS *
            signStepBase ^ canonicalPowSteps (extend D ∅ g) sk msg *
            ∏ l : Fin HT_LAYERS, signStepBase ^ canonicalWotsSteps (extend D ∅ g) sk (signPos (extend D ∅ g) sk msg) l.val := by
            rw [pow_add, pow_add, Finset.prod_pow_eq_pow_sum]
    refine le_trans (avgTable_mono _ hpoint1) ?_
    -- Split 1: peel domain 5 (`P5`) from domains ≠ 5
    let P5 : Query → Prop := fun q => queryDomain q = 5
    rw [avgTable_split D P5]
    have hstep5 : ∀ g_not5 : {q // q ∈ D.filter fun q => ¬ P5 q} → BitVec 256,
        avgTable (D.filter P5) (fun g5 =>
          signStepBase ^ BASE_SIGN_BLOCKS *
            signStepBase ^ canonicalPowSteps (extend D ∅ (mergeTable D P5 g5 g_not5)) sk msg *
            ∏ l : Fin HT_LAYERS,
              signStepBase ^ canonicalWotsSteps (extend D ∅ (mergeTable D P5 g5 g_not5)) sk
                (signPos (extend D ∅ (mergeTable D P5 g5 g_not5)) sk msg) l.val) ≤
        signStepBase ^ BASE_SIGN_BLOCKS *
          signStepBase ^ canonicalPowSteps (extend (D.filter fun q => ¬ P5 q) ∅ g_not5) sk msg *
          wotsMgfBound ^ HT_LAYERS := by
      intro g_not5
      let hNot5 : Hash := extend (D.filter fun q => ¬ P5 q) ∅ g_not5
      have hag5 : ∀ g5, AgreesOutside5 (extend D ∅ (mergeTable D P5 g5 g_not5)) hNot5 := by
        intro g5 q h5
        have hnp : ¬ P5 q := h5
        by_cases hqD : q ∈ D
        · have hqF : q ∈ D.filter (fun q => ¬ P5 q) := Finset.mem_filter.mpr ⟨hqD, hnp⟩
          dsimp only [hNot5]
          rw [extend_empty_mem D _ hqD, extend_empty_mem _ _ hqF]
          simp [mergeTable, hnp]
        · have hqF : q ∉ D.filter (fun q => ¬ P5 q) := fun h => hqD (Finset.mem_filter.mp h).1
          dsimp only [hNot5]
          simp [extend, hqD, hqF]
      set pos0 := signPos hNot5 sk msg
      have hpos0_lt : pos0 < 2 ^ HT_HEIGHT := by
        dsimp only [pos0, signPos]
        cases evalWithAnswerFn hNot5 (grindPow (hashLoNode (hNot5 (qPrfMsg sk msg)))
            (hNot5 (qPrehash (canonicalXmssRoot hNot5 sk 4 0) msg))) with
        | none => decide
        | some p => exact digestPos_lt p.2
      let child0 : Nat → Node := fun l => canonicalChildRoot hNot5 sk l (layerGlobalLeaf pos0 l)
      have hrew : ∀ g5,
          signStepBase ^ BASE_SIGN_BLOCKS *
            signStepBase ^ canonicalPowSteps (extend D ∅ (mergeTable D P5 g5 g_not5)) sk msg *
            (∏ l : Fin HT_LAYERS,
              signStepBase ^ canonicalWotsSteps (extend D ∅ (mergeTable D P5 g5 g_not5)) sk
                (signPos (extend D ∅ (mergeTable D P5 g5 g_not5)) sk msg) l.val) =
          (signStepBase ^ BASE_SIGN_BLOCKS * signStepBase ^ canonicalPowSteps hNot5 sk msg) *
            (∏ i ∈ Finset.Ico 0 (0 + HT_LAYERS),
              signStepBase ^ grindSteps WOTS_MAX_CTR (fun ctr =>
                decide (wotsDigitSum (hashLoNode (extend (D.filter P5) ∅ g5
                  (qWotsDigest i (layerTree pos0 i) (layerLeaf pos0 i) ctr (child0 i)))) = WOTS_TARGET))) := by
        intro g5
        have hag := hag5 g5
        have hpow_eq : canonicalPowSteps (extend D ∅ (mergeTable D P5 g5 g_not5)) sk msg =
            canonicalPowSteps hNot5 sk msg := canonicalPowSteps_congr_outside5 hag sk msg
        have hpos_eq : signPos (extend D ∅ (mergeTable D P5 g5 g_not5)) sk msg = pos0 :=
          signPos_congr_outside5 hag sk msg
        rw [hpow_eq, hpos_eq]
        apply congrArg ((signStepBase ^ BASE_SIGN_BLOCKS * signStepBase ^ canonicalPowSteps hNot5 sk msg) * ·)
        rw [Nat.zero_add]
        refine Finset.prod_bij (fun (l : Fin HT_LAYERS) _ => l.val)
          (fun l _ => Finset.mem_Ico.mpr ⟨Nat.zero_le _, l.isLt⟩)
          (fun a _ b _ h => Fin.ext h)
          (fun i hi => ⟨⟨i, (Finset.mem_Ico.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun l _ => ?_)
        unfold canonicalWotsSteps
        have hch : canonicalChildRoot (extend D ∅ (mergeTable D P5 g5 g_not5)) sk l.val (layerGlobalLeaf pos0 l.val) =
            child0 l.val := canonicalChildRoot_congr_outside45 (fun q _ h5 => hag q h5) sk l.val _
        rw [hch]
        apply congrArg (signStepBase ^ ·)
        refine grindSteps_congr WOTS_MAX_CTR fun c hc => ?_
        have hidx_lt : layerGlobalLeaf pos0 l.val < 2 ^ HT_HEIGHT := by
          unfold layerGlobalLeaf
          rw [Nat.shiftRight_eq_div_pow]
          exact lt_of_le_of_lt (Nat.div_le_self _ _) hpos0_lt
        have hq5_mem : qWotsDigest l.val (layerTree pos0 l.val) (layerLeaf pos0 l.val) c (child0 l.val) ∈ D.filter P5 := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_union_right _ ?_, by dsimp only [P5]; simp⟩
          rw [layerTree_eq_globalDiv pos0 l.val hpos0_lt l.isLt,
              layerLeaf_eq_globalMod pos0 l.val l.isLt]
          exact mem_allDom5Queries l hidx_lt hc _
        have hqD : qWotsDigest l.val (layerTree pos0 l.val) (layerLeaf pos0 l.val) c (child0 l.val) ∈ D :=
          (Finset.mem_filter.mp hq5_mem).1
        have hp5 : P5 (qWotsDigest l.val (layerTree pos0 l.val) (layerLeaf pos0 l.val) c (child0 l.val)) :=
          (Finset.mem_filter.mp hq5_mem).2
        have hval : extend D ∅ (mergeTable D P5 g5 g_not5)
            (qWotsDigest l.val (layerTree pos0 l.val) (layerLeaf pos0 l.val) c (child0 l.val)) =
            extend (D.filter P5) ∅ g5
              (qWotsDigest l.val (layerTree pos0 l.val) (layerLeaf pos0 l.val) c (child0 l.val)) := by
          rw [extend_empty_mem D _ hqD, extend_empty_mem (D.filter P5) _ hq5_mem]
          simp [mergeTable, hp5]
        rw [hval]
      simp_rw [hrew, avgTable_mul_left]
      gcongr
      exact avgTable_wots_layers_mgf_le pos0 hpos0_lt child0 HT_LAYERS 0 (D.filter P5) (le_refl _)
        (fun q hq => ⟨(Finset.mem_filter.mp hq).2, Nat.zero_le _⟩)
        (fun k _ hk ctr hctr => by
          have hidx_lt : layerGlobalLeaf pos0 k < 2 ^ HT_HEIGHT := by
            unfold layerGlobalLeaf
            rw [Nat.shiftRight_eq_div_pow]
            exact lt_of_le_of_lt (Nat.div_le_self _ _) hpos0_lt
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_union_right _ ?_, by dsimp only [P5]; simp⟩
          rw [layerTree_eq_globalDiv pos0 k hpos0_lt (by omega),
              layerLeaf_eq_globalMod pos0 k (by omega)]
          exact mem_allDom5Queries ⟨k, by omega⟩ hidx_lt hctr _)
    refine le_trans (avgTable_mono _ hstep5) ?_
    -- Split 2: peel domain 4 (`P4`) from domains ∉ {4, 5}
    let Dnot5 := D.filter (fun q => ¬ P5 q)
    let P4 : Query → Prop := fun q => queryDomain q = 4
    change avgTable Dnot5 (fun g_not5 =>
      signStepBase ^ BASE_SIGN_BLOCKS *
        signStepBase ^ canonicalPowSteps (extend Dnot5 ∅ g_not5) sk msg *
        wotsMgfBound ^ HT_LAYERS) ≤ _
    rw [avgTable_split Dnot5 P4]
    refine le_trans (avgTable_mono _ fun g_rest => ?_) (by rw [avgTable_const])
    let hRest : Hash := extend (Dnot5.filter fun q => ¬ P4 q) ∅ g_rest
    have hag45 : ∀ g4, AgreesOutside45 (extend Dnot5 ∅ (mergeTable Dnot5 P4 g4 g_rest)) hRest := by
      intro g4 q h4 h5
      have hnp4 : ¬ P4 q := h4
      by_cases hqN5 : q ∈ Dnot5
      · have hqF : q ∈ Dnot5.filter (fun q => ¬ P4 q) := Finset.mem_filter.mpr ⟨hqN5, hnp4⟩
        dsimp only [hRest]
        rw [extend_empty_mem Dnot5 _ hqN5, extend_empty_mem _ _ hqF]
        simp [mergeTable, hnp4]
      · have hqF : q ∉ Dnot5.filter (fun q => ¬ P4 q) := fun h => hqN5 (Finset.mem_filter.mp h).1
        dsimp only [hRest]
        simp [extend, hqN5, hqF]
    let pkRest := canonicalXmssRoot hRest sk 4 0
    let rRest := hashLoNode (hRest (qPrfMsg sk msg))
    let mHashRest := hRest (qPrehash pkRest msg)
    have hrew4 : ∀ g4,
        signStepBase ^ BASE_SIGN_BLOCKS *
          signStepBase ^ canonicalPowSteps (extend Dnot5 ∅ (mergeTable Dnot5 P4 g4 g_rest)) sk msg *
          wotsMgfBound ^ HT_LAYERS =
        (signStepBase ^ BASE_SIGN_BLOCKS * wotsMgfBound ^ HT_LAYERS) *
          signStepBase ^ grindSteps POW_MAX_CTR (fun ctr =>
            powOk (extend (Dnot5.filter P4) ∅ g4 (qMsgDigest ctr rRest mHashRest))) := by
      intro g4
      rw [mul_right_comm]
      apply congrArg ((signStepBase ^ BASE_SIGN_BLOCKS * wotsMgfBound ^ HT_LAYERS) * ·)
      unfold canonicalPowSteps
      dsimp only
      have hag := hag45 g4
      rw [canonicalXmssRoot_congr_outside45 hag sk 4 0,
          hag (qPrfMsg sk msg) (by simp) (by simp),
          hag (qPrehash pkRest msg) (by simp) (by simp)]
      apply congrArg (signStepBase ^ ·)
      refine grindSteps_congr POW_MAX_CTR fun c hc => ?_
      have hq4_mem : qMsgDigest c rRest mHashRest ∈ Dnot5.filter P4 := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_allDom4Queries hc _ _)), by dsimp only [P5]; simp⟩, by dsimp only [P4]; simp⟩
      have hqN5 : qMsgDigest c rRest mHashRest ∈ Dnot5 := (Finset.mem_filter.mp hq4_mem).1
      have hp4 : P4 (qMsgDigest c rRest mHashRest) := (Finset.mem_filter.mp hq4_mem).2
      have hval : extend Dnot5 ∅ (mergeTable Dnot5 P4 g4 g_rest) (qMsgDigest c rRest mHashRest) =
          extend (Dnot5.filter P4) ∅ g4 (qMsgDigest c rRest mHashRest) := by
        rw [extend_empty_mem Dnot5 _ hqN5, extend_empty_mem (Dnot5.filter P4) _ hq4_mem]
        simp [mergeTable, hp4]
      rw [hval]
    simp_rw [hrew4, avgTable_mul_left]
    have hpow_mgf :
        avgTable (Dnot5.filter P4) (fun g4 =>
          signStepBase ^ grindSteps POW_MAX_CTR (fun ctr =>
            powOk (extend (Dnot5.filter P4) ∅ g4 (qMsgDigest ctr rRest mHashRest)))) ≤
        powMgfBound := by
      simp_rw [grindSteps_eq_go]
      exact avgTable_grindSteps_mgf_le powOk (1 / 2 ^ POW_BITS) signStepBase powMgfBound
        (by dsimp [POW_BITS]; rw [one_div]; exact ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num)))
        (by unfold powMgfBound; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
        (le_of_eq powOk_prob_eq.symm)
        powMgfBound_fixpoint
        POW_MAX_CTR (Dnot5.filter P4) (fun ctr => qMsgDigest ctr rRest mHashRest) 0
        (fun i hi => by
          rw [Nat.zero_add]
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_allDom4Queries hi _ _)), by dsimp only [P5]; simp⟩, by dsimp only [P4]; simp⟩)
        (fun i hi j hj heq => qMsgDigest_inj_ctr rRest mHashRest hi hj (by simpa only [Nat.zero_add] using heq))
    calc (signStepBase ^ BASE_SIGN_BLOCKS * wotsMgfBound ^ HT_LAYERS) *
          avgTable (Dnot5.filter P4) _
        ≤ (signStepBase ^ BASE_SIGN_BLOCKS * wotsMgfBound ^ HT_LAYERS) * powMgfBound := by
          gcongr
      _ = signStepBase ^ BASE_SIGN_BLOCKS * powMgfBound * wotsMgfBound ^ HT_LAYERS := by
          rw [mul_right_comm]
      _ ≤ (2 : ENNReal) ^ 15 * powMgfBound * wotsMgfBound ^ HT_LAYERS :=
          mul_le_mul_left (mul_le_mul_left baseSignBlocks_mgf_le _) _
      _ ≤ (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := mgf_product_le

end ShrincsGolfCandidate.Budgets
