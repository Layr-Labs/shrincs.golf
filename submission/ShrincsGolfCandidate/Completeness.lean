import ShrincsGolfCandidate.FiniteTable
import ShrincsGolfCandidate.WotsCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Completeness Proof (`Pr[everyMessageSucceeds] ≥ 1 - 1 / 2^128`)

Proves `Submission.Completeness` for any submission whose `sizes = Params.sizes` and whose
deterministic `output` refines `specProgram`:
1. Deterministic sufficiency: if `grindPow` hits for every `msg : Message` and `grindWots` hits
   for every canonical hypertree leaf `(l, idx)` (`< 2^44` total), then `everyMessageSucceeds = true`.
2. Finite eager-table conditioning on domains `≠ 4, 5`: conditioned on all queries outside domains
   4 and 5, all `r_msg`, `mHash_msg`, and `canonicalChildRoot` are fixed, and the domain-4 / domain-5
   trials are independent uniform draws with success probabilities `1 / 2^17` and `≥ 1 / 431`.
3. Union bound + `Real.add_one_le_exp` + `Real.log_two_lt_d9`:
   `2^256 * (1 - 1/2^17)^35200000 + (< 2^44) * (1 - 1/431)^65536 ≤ 1/2^129 + 1/2^129 = 1/2^128`.
-/

namespace ShrincsGolfCandidate.Completeness

open ShrincsGolf OracleComp OracleComp.EvalDist ShrincsGolfCandidate.Params
  ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec ShrincsGolfCandidate.SpecCorrectness
  ShrincsGolfCandidate.SpecCounts ShrincsGolfCandidate.FiniteTable ShrincsGolfCandidate.WotsCount

/-- Output refinement contract connecting a `Submission` (with `sizes = Params.sizes`) to `specProgram`. -/
def OutputRefines (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  let sub : Submission := ⟨Params.sizes, layout, image⟩
  ∀ (hash : Hash) (p : Program) (input : Input Params.sizes p),
    (evalWithAnswerFn hash (sub.run p input)).output =
      evalWithAnswerFn hash (specProgram p input)

/-! ### Exact trial success probabilities (`1 / 2^17` for PoW, `≥ 1 / 431` for WOTS+C) -/

theorem powOk_prob_eq :
    ((Finset.univ.filter fun v : BitVec 256 => powOk v = true).card : ENNReal) / 2 ^ 256 =
      1 / 2 ^ POW_BITS := by
  have hcard : (Finset.univ.filter fun v : BitVec 256 => powOk v = true).card = 2 ^ 239 := by
    have heq : Fintype.card {v : BitVec 256 // powOk v = true} = 2 ^ 239 := by
      rw [← Fintype.card_fin (2 ^ 239)]
      refine Fintype.card_congr
        { toFun := fun ⟨v, hv⟩ =>
            ⟨v.toNat / 2 ^ 17, by
              have hlt : v.toNat < 2 ^ 256 := v.isLt
              exact Nat.div_lt_of_lt_mul (by omega)⟩
          invFun := fun k =>
            ⟨BitVec.ofNat 256 (k.val * 2 ^ 17), by
              unfold powOk POW_BITS
              simp only [beq_iff_eq, BitVec.toNat_ofNat]
              have hlt : k.val * 2 ^ 17 < 2 ^ 256 := by
                have hk := k.isLt; omega
              rw [Nat.mod_eq_of_lt hlt, Nat.mul_mod_left]⟩
          left_inv := fun ⟨v, hv⟩ => by
            apply Subtype.ext
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_ofNat]
            unfold powOk POW_BITS at hv
            simp only [beq_iff_eq] at hv
            have hdiv : v.toNat / 2 ^ 17 * 2 ^ 17 = v.toNat := by
              have := Nat.div_add_mod v.toNat (2 ^ 17); omega
            rw [hdiv, Nat.mod_eq_of_lt v.isLt]
          right_inv := fun k => by
            apply Fin.ext
            simp only [BitVec.toNat_ofNat]
            have hlt : k.val * 2 ^ 17 < 2 ^ 256 := by have hk := k.isLt; omega
            rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ (by positivity)] }
    simpa [Fintype.card_subtype] using heq
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  dsimp [POW_BITS]
  have h256 : (2 : ENNReal) ^ 256 = 2 ^ 239 * 2 ^ 17 := by rw [← pow_add]
  have hne0 : (2 : ENNReal) ^ 239 ≠ 0 := pow_ne_zero 239 (by norm_num)
  have hnet : (2 : ENNReal) ^ 239 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [h256]
  calc (2 : ENNReal) ^ 239 / (2 ^ 239 * 2 ^ 17)
      = (2 ^ 239 * 1) / (2 ^ 239 * 2 ^ 17) := by rw [mul_one]
    _ = 1 / 2 ^ 17 := ENNReal.mul_div_mul_left _ _ hne0 hnet

theorem wotsHash_prob_ge :
    (1 : ENNReal) / 431 ≤
      ((Finset.univ.filter fun v : BitVec 256 => decide (wotsDigitSum (hashLoNode v) = WOTS_TARGET) = true).card : ENNReal) /
        2 ^ 256 := by
  have hlo_app : ∀ (hi lo : Node), hashLoNode (hi ++ lo) = lo := fun hi lo => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    simp only [hashLoNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      Nat.zero_add, hi_lt, decide_true, Bool.true_and, ↓reduceIte]
  have hhi_app : ∀ (hi lo : Node), hashHiNode (hi ++ lo) = hi := fun hi lo => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    have hge : ¬ (128 + i < 128) := by omega
    simp only [hashHiNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hi_lt, decide_true, Bool.true_and, hge, ↓reduceIte, Nat.add_sub_cancel_left]
  have heta : ∀ (v : BitVec 256), hashHiNode v ++ hashLoNode v = v := fun v => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    simp only [hashHiNode, hashLoNode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      Nat.zero_add]
    split_ifs with h
    · simp [h]
    · have hsub : i - 128 < 128 := by omega
      have hadd : 128 + (i - 128) = i := by omega
      simp [hsub, hadd]
  have hcard :
      (Finset.univ.filter fun v : BitVec 256 => decide (wotsDigitSum (hashLoNode v) = WOTS_TARGET) = true).card =
      2 ^ 128 * (Finset.univ.filter fun d : Node => wotsDigitSum d = WOTS_TARGET).card := by
    have heq :
        Fintype.card {v : BitVec 256 // decide (wotsDigitSum (hashLoNode v) = WOTS_TARGET) = true} =
        Fintype.card (Node × {d : Node // wotsDigitSum d = WOTS_TARGET}) := by
      refine Fintype.card_congr
        { toFun := fun ⟨v, hv⟩ =>
            (hashHiNode v, ⟨hashLoNode v, of_decide_eq_true hv⟩)
          invFun := fun ⟨hi, ⟨lo, hlo⟩⟩ =>
            ⟨hi ++ lo, by rw [hlo_app, decide_eq_true_iff]; exact hlo⟩
          left_inv := fun ⟨v, _⟩ => Subtype.ext (heta v)
          right_inv := fun ⟨hi, ⟨lo, _⟩⟩ => Prod.ext (hhi_app hi lo) (Subtype.ext (hlo_app hi lo)) }
    rw [Fintype.card_prod] at heq
    have hcardNode : Fintype.card Node = 2 ^ 128 := card_bitvec 128
    rw [hcardNode, Fintype.card_subtype, Fintype.card_subtype] at heq
    exact heq
  rw [hcard, Nat.cast_mul]
  have h256 : (2 : ENNReal) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
  have hne0 : (2 : ENNReal) ^ 128 ≠ 0 := pow_ne_zero 128 (by norm_num)
  have hnet : (2 : ENNReal) ^ 128 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h128 : ((2 ^ 128 : Nat) : ENNReal) = (2 : ENNReal) ^ 128 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [h128, h256, ENNReal.mul_div_mul_left _ _ hne0 hnet]
  exact wotsTarget_prob_ge

/-! ### Query injectivity on counters -/

theorem qMsgDigest_inj_ctr (r : Node) (mHash : BitVec 256)
    {c1 c2 : Nat} (h1 : c1 < POW_MAX_CTR) (h2 : c2 < POW_MAX_CTR)
    (heq : qMsgDigest c1 r mHash = qMsgDigest c2 r mHash) : c1 = c2 := by
  have hw := congrArg (fun q => hdrF3 (queryWord q 0)) heq
  unfold qMsgDigest query1 at hw
  rw [queryWord_queryOfWords (i := ⟨0, by decide⟩),
      queryWord_queryOfWords (i := ⟨0, by decide⟩)] at hw
  change hdrF3 (hdr0 4 0 0 c1) = hdrF3 (hdr0 4 0 0 c2) at hw
  rw [hdrF3_hdr0, hdrF3_hdr0] at hw
  dsimp [POW_MAX_CTR] at h1 h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
  exact hw

theorem qWotsDigest_inj_ctr (layer tree leaf : Nat) (root : Node)
    {c1 c2 : Nat} (h1 : c1 < WOTS_MAX_CTR) (h2 : c2 < WOTS_MAX_CTR)
    (heq : qWotsDigest layer tree leaf c1 root = qWotsDigest layer tree leaf c2 root) : c1 = c2 := by
  have hw := congrArg (fun q => hdrF3 (queryWord q 0)) heq
  unfold qWotsDigest query1 at hw
  rw [queryWord_queryOfWords (i := ⟨0, by decide⟩),
      queryWord_queryOfWords (i := ⟨0, by decide⟩)] at hw
  change hdrF3 (hdr0 5 layer leaf c1) = hdrF3 (hdr0 5 layer leaf c2) at hw
  rw [hdrF3_hdr0, hdrF3_hdr0] at hw
  dsimp [WOTS_MAX_CTR] at h1 h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
  exact hw

attribute [local irreducible] qMsgDigest qWotsDigest

/-! ### Numeric exponential tail bounds via `Real.add_one_le_exp` & `Real.log_two_lt_d9` -/

theorem one_sub_pow_le_inv_two_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M k : Nat} (hlog : (k : ℝ) * Real.log 2 ≤ (M : ℝ) * p) :
    ((1 : ENNReal) - ENNReal.ofReal p) ^ M ≤ 1 / (2 : ENNReal) ^ k := by
  have hsub : (1 : ENNReal) - ENNReal.ofReal p = ENNReal.ofReal (1 - p) := by
    rw [ENNReal.ofReal_sub 1 hp0, ENNReal.ofReal_one]
  rw [hsub, ← ENNReal.ofReal_pow (by linarith)]
  have hr : (1 - p) ^ M ≤ 1 / (2 : ℝ) ^ k := by
    have h1 : 1 - p ≤ Real.exp (-p) := by
      have := Real.add_one_le_exp (-p); linarith
    have h2 : (1 - p) ^ M ≤ (Real.exp (-p)) ^ M :=
      pow_le_pow_left₀ (by linarith) h1 M
    rw [← Real.exp_nat_mul] at h2
    have h3 : Real.exp ((M : ℝ) * (-p)) ≤ Real.exp (-(k : ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr; linarith
    have h4 : Real.exp (-(k : ℝ) * Real.log 2) = 1 / (2 : ℝ) ^ k := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    linarith
  calc ENNReal.ofReal ((1 - p) ^ M)
      ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal hr
    _ = 1 / (2 : ENNReal) ^ k := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, one_div]

theorem pow_failure_bound :
    (2 : ENNReal) ^ 256 * ((1 : ENNReal) - 1 / 2 ^ POW_BITS) ^ POW_MAX_CTR ≤ 1 / 2 ^ 129 := by
  have h1 : (1 : ENNReal) / 2 ^ POW_BITS = ENNReal.ofReal (1 / (2 : ℝ) ^ 17) := by
    dsimp [POW_BITS]
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [h1]
  have htail : ((1 : ENNReal) - ENNReal.ofReal (1 / (2 : ℝ) ^ 17)) ^ POW_MAX_CTR ≤ 1 / (2 : ENNReal) ^ 385 := by
    apply one_sub_pow_le_inv_two_pow (by positivity) (by norm_num)
    have hln := Real.log_two_lt_d9
    dsimp [POW_MAX_CTR]
    linarith
  calc (2 : ENNReal) ^ 256 * ((1 : ENNReal) - ENNReal.ofReal (1 / (2 : ℝ) ^ 17)) ^ POW_MAX_CTR
      ≤ (2 : ENNReal) ^ 256 * (1 / 2 ^ 385) := by gcongr
    _ = 1 / 2 ^ 129 := by
        have h385 : (2 : ENNReal) ^ 385 = 2 ^ 256 * 2 ^ 129 := by rw [← pow_add]
        rw [h385, one_div, one_div, ENNReal.mul_inv (Or.inl (pow_ne_zero 256 (by norm_num)))
          (Or.inl (ENNReal.pow_ne_top (by norm_num))), ← mul_assoc,
          ENNReal.mul_inv_cancel (pow_ne_zero 256 (by norm_num)) (ENNReal.pow_ne_top (by norm_num)),
          one_mul]

theorem wots_failure_bound :
    ((∑ l : Fin HT_LAYERS, 2 ^ (HT_HEIGHT - layerShift l.val) : Nat) : ENNReal) *
      ((1 : ENNReal) - 1 / 431) ^ WOTS_MAX_CTR ≤ 1 / 2 ^ 129 := by
  have hcnt : (∑ l : Fin HT_LAYERS, 2 ^ (HT_HEIGHT - layerShift l.val)) ≤ 2 ^ 44 := by decide
  have h1 : (1 : ENNReal) / 431 = ENNReal.ofReal (1 / (431 : ℝ)) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [h1]
  have htail : ((1 : ENNReal) - ENNReal.ofReal (1 / (431 : ℝ))) ^ WOTS_MAX_CTR ≤ 1 / (2 : ENNReal) ^ 173 := by
    apply one_sub_pow_le_inv_two_pow (by positivity) (by norm_num)
    have hln := Real.log_two_lt_d9
    dsimp [WOTS_MAX_CTR]
    linarith
  calc ((∑ l : Fin HT_LAYERS, 2 ^ (HT_HEIGHT - layerShift l.val) : Nat) : ENNReal) *
        ((1 : ENNReal) - ENNReal.ofReal (1 / 431)) ^ WOTS_MAX_CTR
      ≤ (2 : ENNReal) ^ 44 * (1 / 2 ^ 173) := by
        have hcnt' : ((∑ l : Fin HT_LAYERS, 2 ^ (HT_HEIGHT - layerShift l.val) : Nat) : ENNReal) ≤ (2 : ENNReal) ^ 44 := by
          exact_mod_cast hcnt
        gcongr
    _ = 1 / 2 ^ 129 := by
        have h173 : (2 : ENNReal) ^ 173 = 2 ^ 44 * 2 ^ 129 := by rw [← pow_add]
        rw [h173, one_div, one_div, ENNReal.mul_inv (Or.inl (pow_ne_zero 44 (by norm_num)))
          (Or.inl (ENNReal.pow_ne_top (by norm_num))), ← mul_assoc,
          ENNReal.mul_inv_cancel (pow_ne_zero 44 (by norm_num)) (ENNReal.pow_ne_top (by norm_num)),
          one_mul]

/-! ### Deterministic sufficiency for `everyMessageSucceeds` -/

theorem honest_success_of_sign_isSome {layout : Layout} {image : Program → Riscv.Image}
    (ref : OutputRefines layout image) (hash : Hash) (sk : SecretKey) (msg : Message)
    (hsome : (evalWithAnswerFn hash (signSpec sk msg)).isSome = true) :
    (evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).honest sk msg)).success = true := by
  have hk := ref hash .keygen sk
  have hs := ref hash .sign (sk, msg)
  have hkg : evalWithAnswerFn hash (specProgram .keygen sk) = some (evalWithAnswerFn hash (keygenSpec sk)) := by
    change evalWithAnswerFn hash (some <$> keygenSpec sk) = _
    rw [evalWithAnswerFn_map]
  have hsg : evalWithAnswerFn hash (specProgram .sign (sk, msg)) =
      Option.map encodeSig (evalWithAnswerFn hash (signSpec sk msg)) := by
    change evalWithAnswerFn hash (Option.map encodeSig <$> signSpec sk msg) = _
    rw [evalWithAnswerFn_map]
  cases hsign_eq : evalWithAnswerFn hash (signSpec sk msg) with
  | none => simp [hsign_eq] at hsome
  | some sig =>
    rw [hsign_eq] at hsg
    have hk' : (evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).run .keygen sk)).output =
        some (evalWithAnswerFn hash (keygenSpec sk)) := hk.trans hkg
    have hs' : (evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).run .sign (sk, msg))).output =
        some (encodeSig sig) := hs.trans hsg
    unfold Submission.honest
    simp only [evalWithAnswerFn_bind, hk', hs', evalWithAnswerFn_pure]
    have hv := ref hash .verify (msg, evalWithAnswerFn hash (keygenSpec sk), encodeSig sig)
    rw [hv]
    change (evalWithAnswerFn hash
      ((fun ok => if ok = true then some () else none) <$>
        verifySpec msg (evalWithAnswerFn hash (keygenSpec sk)) (decodeSig (encodeSig sig)))).isSome = true
    rw [evalWithAnswerFn_map, decodeSig_encodeSig, verifySpec_signSpec hash sk msg sig hsign_eq]
    rfl

theorem everyMessageSucceeds_of_all_honest {layout : Layout} {image : Program → Riscv.Image}
    (hash : Hash) (sk : SecretKey)
    (hall : ∀ msg, (evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).honest sk msg)).success = true) :
    evalWithAnswerFn hash ((Submission.mk Params.sizes layout image).everyMessageSucceeds sk) = true := by
  have hloop : ∀ (msgs : List Message),
      evalWithAnswerFn hash
        (forIn msgs true fun msg ok => do
          let res ← (Submission.mk Params.sizes layout image).honest sk msg
          pure (ForInStep.yield (ok && res.success))) = true := by
    intro msgs
    induction msgs with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg msgs ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hall, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using hloop Finset.univ.toList

/-! ### Main Completeness Theorem -/

/-- All domain-4 queries that any `grindPow` call can make (finite!). -/
noncomputable def allDom4Queries : Finset Query :=
  (Finset.univ : Finset (Fin POW_MAX_CTR)).biUnion fun c =>
    (Finset.univ : Finset Node).biUnion fun r =>
      (Finset.univ : Finset (BitVec 256)).image fun m =>
        qMsgDigest c.val r m

theorem mem_allDom4Queries {ctr : Nat} (hctr : ctr < POW_MAX_CTR) (r : Node) (mHash : BitVec 256) :
    qMsgDigest ctr r mHash ∈ allDom4Queries := by
  unfold allDom4Queries
  rw [Finset.mem_biUnion]
  refine ⟨⟨ctr, hctr⟩, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨r, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_image]
  exact ⟨mHash, Finset.mem_univ _, rfl⟩

/-- All domain-5 queries that any canonical `grindWots` call can make (finite!). -/
noncomputable def allDom5Queries : Finset Query :=
  (Finset.univ : Finset (Fin HT_LAYERS)).biUnion fun l =>
    (Finset.univ : Finset (Fin (2 ^ HT_HEIGHT))).biUnion fun idx =>
      (Finset.univ : Finset (Fin WOTS_MAX_CTR)).biUnion fun c =>
        (Finset.univ : Finset Node).image fun root =>
          qWotsDigest l.val (idx.val / 2 ^ layerHp l.val) (idx.val % 2 ^ layerHp l.val) c.val root

theorem mem_allDom5Queries (l : Fin HT_LAYERS) {idx : Nat} (hidx : idx < 2 ^ HT_HEIGHT)
    {ctr : Nat} (hctr : ctr < WOTS_MAX_CTR) (root : Node) :
    qWotsDigest l.val (idx / 2 ^ layerHp l.val) (idx % 2 ^ layerHp l.val) ctr root ∈ allDom5Queries := by
  unfold allDom5Queries
  rw [Finset.mem_biUnion]
  refine ⟨l, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨⟨idx, hidx⟩, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨⟨ctr, hctr⟩, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_image]
  exact ⟨root, Finset.mem_univ _, rfl⟩

attribute [local irreducible] allDom4Queries allDom5Queries

theorem completeness {layout : Layout} {image : Program → Riscv.Image}
    (ref : OutputRefines layout image) :
    (Submission.mk Params.sizes layout image).Completeness := by
  classical
  intro sk
  let sub : Submission := ⟨Params.sizes, layout, image⟩
  let D : Finset Query := footprintH (sub.everyMessageSucceeds sk) ∪ allDom4Queries ∪ allDom5Queries
  have hD : footprintH (sub.everyMessageSucceeds sk) ⊆ D := by
    intro q hq; exact Finset.mem_union_left _ (Finset.mem_union_left _ hq)
  -- Convert `Pr[= true] ≥ 1 - FAILURE` to `Pr[= false] ≤ FAILURE`
  have hsum_bool :
      Pr[= true | withRandomOracle (sub.everyMessageSucceeds sk)] +
      Pr[= false | withRandomOracle (sub.everyMessageSucceeds sk)] = 1 := by
    have h1 := probEvent_withRandomOracle_eq_avgTable (sub.everyMessageSucceeds sk) D hD (fun b => b = true)
    have h2 := probEvent_withRandomOracle_eq_avgTable (sub.everyMessageSucceeds sk) D hD (fun b => b = false)
    rw [← probEvent_eq_eq_probOutput, ← probEvent_eq_eq_probOutput, h1, h2, ← avgTable_add]
    have hconst : ∀ g,
        ((if evalWithAnswerFn (extend D ∅ g) (sub.everyMessageSucceeds sk) = true then (1 : ENNReal) else 0) +
         (if evalWithAnswerFn (extend D ∅ g) (sub.everyMessageSucceeds sk) = false then 1 else 0)) = 1 := by
      intro g; cases evalWithAnswerFn (extend D ∅ g) (sub.everyMessageSucceeds sk) <;> simp
    simp_rw [hconst, avgTable_const]
  suffices hbad : Pr[= false | withRandomOracle (sub.everyMessageSucceeds sk)] ≤ FAILURE by
    have hle : 1 - FAILURE ≤ Pr[= true | withRandomOracle (sub.everyMessageSucceeds sk)] := by
      apply tsub_le_iff_right.mpr
      calc (1 : ENNReal)
          = Pr[= true | withRandomOracle (sub.everyMessageSucceeds sk)] +
            Pr[= false | withRandomOracle (sub.everyMessageSucceeds sk)] := hsum_bool.symm
        _ ≤ Pr[= true | withRandomOracle (sub.everyMessageSucceeds sk)] + FAILURE := by gcongr
    exact hle
  rw [← probEvent_eq_eq_probOutput,
    probEvent_withRandomOracle_eq_avgTable (sub.everyMessageSucceeds sk) D hD (fun b => b = false)]
  -- Split `D` into domains {4, 5} vs all other domains
  let P45 : Query → Prop := fun q => queryDomain q = 4 ∨ queryDomain q = 5
  rw [avgTable_split D P45]
  refine le_trans (avgTable_mono _ fun g_rest => ?_) (by rw [avgTable_const])
  -- Fix the hash outside domains 4 and 5
  let hRest : Hash := extend (D.filter fun q => ¬ P45 q) ∅ g_rest
  have hag : ∀ g45, AgreesOutside45 (extend D ∅ (mergeTable D P45 g45 g_rest)) hRest := by
    intro g45 q h4 h5
    have hnp : ¬ P45 q := by simp [P45, h4, h5]
    by_cases hqD : q ∈ D
    · have hqF : q ∈ D.filter (fun q => ¬ P45 q) := Finset.mem_filter.mpr ⟨hqD, hnp⟩
      dsimp only [hRest]
      rw [extend_empty_mem D _ hqD, extend_empty_mem _ _ hqF]
      simp [mergeTable, hnp]
    · have hqF : q ∉ D.filter (fun q => ¬ P45 q) := fun h => hqD (Finset.mem_filter.mp h).1
      dsimp only [hRest]
      simp [extend, hqD, hqF]
  let pkRest := canonicalXmssRoot hRest sk 4 0
  let rRest : Message → Node := fun msg => hashLoNode (hRest (qPrfMsg sk msg))
  let mHashRest : Message → BitVec 256 := fun msg => hRest (qPrehash pkRest msg)
  let childRest : (l : Fin HT_LAYERS) → Nat → Node := fun l idx => canonicalChildRoot hRest sk l.val idx
  -- Pointwise union bound for each g45
  have hpoint : ∀ g45,
      (if evalWithAnswerFn (extend D ∅ (mergeTable D P45 g45 g_rest)) (sub.everyMessageSucceeds sk) = false
       then (1 : ENNReal) else 0) ≤
      (∑ msg : Message,
        if ∀ i < POW_MAX_CTR, powOk (extend (D.filter P45) ∅ g45 (qMsgDigest i (rRest msg) (mHashRest msg))) = false
        then (1 : ENNReal) else 0) +
      (∑ l : Fin HT_LAYERS, ∑ idx : Fin (2 ^ (HT_HEIGHT - layerShift l.val)),
        if ∀ i < WOTS_MAX_CTR,
          decide (wotsDigitSum (hashLoNode (extend (D.filter P45) ∅ g45
            (qWotsDigest l.val (idx.val / 2 ^ layerHp l.val) (idx.val % 2 ^ layerHp l.val) i
              (childRest l idx.val)))) = WOTS_TARGET) = false
        then (1 : ENNReal) else 0) := by
    intro g45
    set hFull := extend D ∅ (mergeTable D P45 g45 g_rest)
    by_cases hf : evalWithAnswerFn hFull (sub.everyMessageSucceeds sk) = false
    · rw [if_pos hf]
      by_contra hnot
      push Not at hnot
      -- If the RHS < 1, every indicator term (each 0 or 1) must be 0!
      have hpow_all : ∀ msg : Message,
          ∃ ctr < POW_MAX_CTR,
            powOk (hFull (qMsgDigest ctr (hashLoNode (hFull (qPrfMsg sk msg)))
              (hFull (qPrehash (canonicalXmssRoot hFull sk 4 0) msg)))) = true := by
        intro msg
        have hlt1 : (if ∀ i < POW_MAX_CTR,
            powOk (extend (D.filter P45) ∅ g45 (qMsgDigest i (rRest msg) (mHashRest msg))) = false
            then (1 : ENNReal) else 0) < 1 := by
          refine lt_of_le_of_lt ?_ hnot
          have h1 := Finset.single_le_sum
            (f := fun msg' : Message =>
              if ∀ i < POW_MAX_CTR, powOk (extend (D.filter P45) ∅ g45 (qMsgDigest i (rRest msg') (mHashRest msg'))) = false
              then (1 : ENNReal) else 0)
            (fun _ _ => zero_le) (Finset.mem_univ msg)
          exact le_trans h1 le_self_add
        have hnotall : ¬ ∀ i < POW_MAX_CTR,
            powOk (extend (D.filter P45) ∅ g45 (qMsgDigest i (rRest msg) (mHashRest msg))) = false := by
          intro ha; rw [if_pos ha] at hlt1; exact lt_irrefl 1 hlt1
        push Not at hnotall
        obtain ⟨ctr, hctr, hok⟩ := hnotall
        have hok' : powOk (extend (D.filter P45) ∅ g45 (qMsgDigest ctr (rRest msg) (mHashRest msg))) = true := by
          cases h : powOk (extend (D.filter P45) ∅ g45 (qMsgDigest ctr (rRest msg) (mHashRest msg)))
          · exact absurd h hok
          · rfl
        refine ⟨ctr, hctr, ?_⟩
        have hq4 : qMsgDigest ctr (rRest msg) (mHashRest msg) ∈ D.filter P45 := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (mem_allDom4Queries hctr _ _)),
            Or.inl (by simp)⟩
        have hqD : qMsgDigest ctr (rRest msg) (mHashRest msg) ∈ D := (Finset.mem_filter.mp hq4).1
        have hval_eq : hFull (qMsgDigest ctr (rRest msg) (mHashRest msg)) =
            extend (D.filter P45) ∅ g45 (qMsgDigest ctr (rRest msg) (mHashRest msg)) := by
          dsimp only [hFull]
          rw [extend_empty_mem D _ hqD, extend_empty_mem (D.filter P45) _ hq4]
          have hp4 : P45 (qMsgDigest ctr (rRest msg) (mHashRest msg)) := Or.inl (by simp)
          simp [mergeTable, hp4]
        have harg : qMsgDigest ctr (hashLoNode (hFull (qPrfMsg sk msg)))
            (hFull (qPrehash (canonicalXmssRoot hFull sk 4 0) msg)) =
            qMsgDigest ctr (rRest msg) (mHashRest msg) := by
          have hag' : AgreesOutside45 hFull hRest := hag g45
          rw [canonicalXmssRoot_congr_outside45 hag' sk 4 0,
            hag' (qPrfMsg sk msg) (by simp) (by simp),
            hag' (qPrehash pkRest msg) (by simp) (by simp)]
        rw [harg, hval_eq]
        exact hok'
      have hwots_all : ∀ (l : Fin HT_LAYERS) (idx : Nat), idx < 2 ^ (HT_HEIGHT - layerShift l.val) →
          ∃ ctr < WOTS_MAX_CTR,
            wotsDigitSum (hashLoNode (hFull (qWotsDigest l.val (idx / 2 ^ layerHp l.val)
              (idx % 2 ^ layerHp l.val) ctr (canonicalChildRoot hFull sk l.val idx)))) = WOTS_TARGET := by
        intro l idx hidx
        have hlt1 : (if ∀ i < WOTS_MAX_CTR,
            decide (wotsDigitSum (hashLoNode (extend (D.filter P45) ∅ g45
              (qWotsDigest l.val (idx / 2 ^ layerHp l.val) (idx % 2 ^ layerHp l.val) i
                (childRest l idx)))) = WOTS_TARGET) = false
            then (1 : ENNReal) else 0) < 1 := by
          refine lt_of_le_of_lt ?_ hnot
          have h1 := Finset.single_le_sum
            (f := fun idx' : Fin (2 ^ (HT_HEIGHT - layerShift l.val)) =>
              if ∀ i < WOTS_MAX_CTR,
                decide (wotsDigitSum (hashLoNode (extend (D.filter P45) ∅ g45
                  (qWotsDigest l.val (idx'.val / 2 ^ layerHp l.val) (idx'.val % 2 ^ layerHp l.val) i
                    (childRest l idx'.val)))) = WOTS_TARGET) = false
              then (1 : ENNReal) else 0)
            (fun _ _ => zero_le) (Finset.mem_univ (⟨idx, hidx⟩ : Fin _))
          have h2 := Finset.single_le_sum
            (f := fun l' : Fin HT_LAYERS =>
              ∑ idx' : Fin (2 ^ (HT_HEIGHT - layerShift l'.val)),
                if ∀ i < WOTS_MAX_CTR,
                  decide (wotsDigitSum (hashLoNode (extend (D.filter P45) ∅ g45
                    (qWotsDigest l'.val (idx'.val / 2 ^ layerHp l'.val) (idx'.val % 2 ^ layerHp l'.val) i
                      (childRest l' idx'.val)))) = WOTS_TARGET) = false
                then (1 : ENNReal) else 0)
            (fun _ _ => zero_le) (Finset.mem_univ l)
          exact le_trans (le_trans h1 h2) le_add_self
        have hnotall : ¬ ∀ i < WOTS_MAX_CTR,
            decide (wotsDigitSum (hashLoNode (extend (D.filter P45) ∅ g45
              (qWotsDigest l.val (idx / 2 ^ layerHp l.val) (idx % 2 ^ layerHp l.val) i
                (childRest l idx)))) = WOTS_TARGET) = false := by
          intro ha; rw [if_pos ha] at hlt1; exact lt_irrefl 1 hlt1
        push Not at hnotall
        obtain ⟨ctr, hctr, hok⟩ := hnotall
        have hok' : wotsDigitSum (hashLoNode (extend (D.filter P45) ∅ g45
            (qWotsDigest l.val (idx / 2 ^ layerHp l.val) (idx % 2 ^ layerHp l.val) ctr
              (childRest l idx)))) = WOTS_TARGET := by
          by_contra hne; exact hok (decide_eq_false hne)
        refine ⟨ctr, hctr, ?_⟩
        have hidx43 : idx < 2 ^ HT_HEIGHT :=
          lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
        have hq5 : qWotsDigest l.val (idx / 2 ^ layerHp l.val) (idx % 2 ^ layerHp l.val) ctr
            (childRest l idx) ∈ D.filter P45 := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_union_right _ (mem_allDom5Queries l hidx43 hctr _), Or.inr (by simp)⟩
        have hqD : qWotsDigest l.val (idx / 2 ^ layerHp l.val) (idx % 2 ^ layerHp l.val) ctr
            (childRest l idx) ∈ D := (Finset.mem_filter.mp hq5).1
        have hval_eq : hFull (qWotsDigest l.val (idx / 2 ^ layerHp l.val) (idx % 2 ^ layerHp l.val) ctr
              (childRest l idx)) =
            extend (D.filter P45) ∅ g45 (qWotsDigest l.val (idx / 2 ^ layerHp l.val)
              (idx % 2 ^ layerHp l.val) ctr (childRest l idx)) := by
          dsimp only [hFull]
          rw [extend_empty_mem D _ hqD, extend_empty_mem (D.filter P45) _ hq5]
          have hp5 : P45 (qWotsDigest l.val (idx / 2 ^ layerHp l.val) (idx % 2 ^ layerHp l.val) ctr
              (childRest l idx)) := Or.inr (by simp)
          simp [mergeTable, hp5]
        have hag' : AgreesOutside45 hFull hRest := hag g45
        rw [canonicalChildRoot_congr_outside45 hag' sk l.val idx, hval_eq]
        exact hok'
      have htrue : evalWithAnswerFn hFull (sub.everyMessageSucceeds sk) = true :=
        everyMessageSucceeds_of_all_honest hFull sk fun msg =>
          honest_success_of_sign_isSome ref hFull sk msg
            (eval_signSpec_isSome_of_good hFull sk msg (hpow_all msg) hwots_all)
      rw [htrue] at hf; cases hf
    · rw [if_neg hf]; exact zero_le
  refine le_trans (avgTable_mono _ hpoint) ?_
  rw [avgTable_add, avgTable_finset_sum, avgTable_finset_sum]
  simp_rw [avgTable_finset_sum]
  have hpow_term : ∀ msg : Message,
      avgTable (D.filter P45) (fun g45 =>
        if ∀ i < POW_MAX_CTR, powOk (extend (D.filter P45) ∅ g45 (qMsgDigest i (rRest msg) (mHashRest msg))) = false
        then 1 else 0) ≤ (1 - 1 / 2 ^ POW_BITS) ^ POW_MAX_CTR := by
    intro msg
    have hle := avgTable_allFail_le powOk (1 / 2 ^ POW_BITS)
      (by dsimp [POW_BITS]; rw [one_div]; exact ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num)))
      (le_of_eq powOk_prob_eq.symm)
      POW_MAX_CTR (D.filter P45) (fun i => qMsgDigest i (rRest msg) (mHashRest msg)) 0
      (fun i hi => by
        apply Finset.mem_filter.mpr
        rw [Nat.zero_add]
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (mem_allDom4Queries hi _ _)),
          Or.inl (by simp)⟩)
      (fun i hi j hj heq => qMsgDigest_inj_ctr (rRest msg) (mHashRest msg) hi hj (by simpa only [Nat.zero_add] using heq))
    refine le_trans (avgTable_mono _ fun g45 => ?_) hle
    have hiff :
        (∀ i < POW_MAX_CTR, powOk (extend (D.filter P45) ∅ g45 (qMsgDigest i (rRest msg) (mHashRest msg))) = false) ↔
        (∀ i < POW_MAX_CTR, powOk (extend (D.filter P45) ∅ g45 (qMsgDigest (0 + i) (rRest msg) (mHashRest msg))) = false) := by
      constructor <;> intro h i hi
      · rw [Nat.zero_add]; exact h i hi
      · rw [← Nat.zero_add i]; exact h i hi
    by_cases h : ∀ i < POW_MAX_CTR, powOk (extend (D.filter P45) ∅ g45 (qMsgDigest i (rRest msg) (mHashRest msg))) = false
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h]; exact zero_le
  have hwots_term : ∀ (l : Fin HT_LAYERS) (idx : Fin (2 ^ (HT_HEIGHT - layerShift l.val))),
      avgTable (D.filter P45) (fun g45 =>
        if ∀ i < WOTS_MAX_CTR,
          decide (wotsDigitSum (hashLoNode (extend (D.filter P45) ∅ g45
            (qWotsDigest l.val (idx.val / 2 ^ layerHp l.val) (idx.val % 2 ^ layerHp l.val) i
              (childRest l idx.val)))) = WOTS_TARGET) = false
        then 1 else 0) ≤ (1 - 1 / 431) ^ WOTS_MAX_CTR := by
    intro l idx
    have hidx43 : idx.val < 2 ^ HT_HEIGHT :=
      lt_of_lt_of_le idx.isLt (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have hle := avgTable_allFail_le (fun v => decide (wotsDigitSum (hashLoNode v) = WOTS_TARGET))
      (1 / 431) (by rw [one_div]; exact ENNReal.inv_le_one.mpr (by norm_num)) wotsHash_prob_ge
      WOTS_MAX_CTR (D.filter P45)
      (fun i => qWotsDigest l.val (idx.val / 2 ^ layerHp l.val) (idx.val % 2 ^ layerHp l.val) i (childRest l idx.val)) 0
      (fun i hi => by
        apply Finset.mem_filter.mpr
        rw [Nat.zero_add]
        exact ⟨Finset.mem_union_right _ (mem_allDom5Queries l hidx43 hi _), Or.inr (by simp)⟩)
      (fun i hi j hj heq => qWotsDigest_inj_ctr _ _ _ _ hi hj (by simpa only [Nat.zero_add] using heq))
    refine le_trans (avgTable_mono _ fun g45 => ?_) hle
    have hiff :
        (∀ i < WOTS_MAX_CTR,
          decide (wotsDigitSum (hashLoNode (extend (D.filter P45) ∅ g45
            (qWotsDigest l.val (idx.val / 2 ^ layerHp l.val) (idx.val % 2 ^ layerHp l.val) i
              (childRest l idx.val)))) = WOTS_TARGET) = false) ↔
        (∀ i < WOTS_MAX_CTR,
          decide (wotsDigitSum (hashLoNode (extend (D.filter P45) ∅ g45
            (qWotsDigest l.val (idx.val / 2 ^ layerHp l.val) (idx.val % 2 ^ layerHp l.val) (0 + i)
              (childRest l idx.val)))) = WOTS_TARGET) = false) := by
      constructor <;> intro h i hi
      · rw [Nat.zero_add]; exact h i hi
      · rw [← Nat.zero_add i]; exact h i hi
    by_cases h : ∀ i < WOTS_MAX_CTR,
        decide (wotsDigitSum (hashLoNode (extend (D.filter P45) ∅ g45
          (qWotsDigest l.val (idx.val / 2 ^ layerHp l.val) (idx.val % 2 ^ layerHp l.val) i
            (childRest l idx.val)))) = WOTS_TARGET) = false
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h]; exact zero_le
  calc (∑ msg : Message, avgTable (D.filter P45) _) +
       (∑ l : Fin HT_LAYERS, ∑ idx : Fin (2 ^ (HT_HEIGHT - layerShift l.val)), avgTable (D.filter P45) _)
      ≤ (∑ _msg : Message, ((1 : ENNReal) - 1 / 2 ^ POW_BITS) ^ POW_MAX_CTR) +
        (∑ l : Fin HT_LAYERS, ∑ _idx : Fin (2 ^ (HT_HEIGHT - layerShift l.val)),
          ((1 : ENNReal) - 1 / 431) ^ WOTS_MAX_CTR) := by
        gcongr with msg _ l _ idx _
        · exact hpow_term msg
        · exact hwots_term l idx
    _ = (2 : ENNReal) ^ 256 * ((1 : ENNReal) - 1 / 2 ^ POW_BITS) ^ POW_MAX_CTR +
        ((∑ l : Fin HT_LAYERS, 2 ^ (HT_HEIGHT - layerShift l.val) : Nat) : ENNReal) *
          ((1 : ENNReal) - 1 / 431) ^ WOTS_MAX_CTR := by
        simp only [Finset.sum_const, Finset.card_univ, card_bitvec, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 1 / 2 ^ 129 + 1 / 2 ^ 129 := add_le_add pow_failure_bound wots_failure_bound
    _ = FAILURE := by
        unfold FAILURE
        have h129 : (2 : ENNReal) ^ 129 = 2 * 2 ^ 128 := by rw [pow_succ']
        rw [h129, ← two_mul, one_div, one_div,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

end ShrincsGolfCandidate.Completeness
