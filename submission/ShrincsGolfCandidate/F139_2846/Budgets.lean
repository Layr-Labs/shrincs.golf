import ShrincsGolfCandidate.F139_2846.Completeness

/-!
# F139_2846 compression budgets and verification ceilings

The signing moment uses the deterministic compression ceiling and a geometric trial bound
in each of the five independent digest domains. Each bucket-limited WOTS search costs
at most the corresponding search with the full simplex horizon.
-/

namespace ShrincsGolfCandidate.F139_2846.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F139_2846
open Requests Digits DigitsCarry OccOwner BgsCode Spec Wire Completeness Simplex
open scoped ENNReal BigOperators

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false

/-- Compression upper-bound refinement interface for `F139_2846` keygen and sign. -/
def F5CompressionBounds (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  (∀ h sk, (evalWithAnswerFn h ((f5Sub layout image).run .keygen sk)).compressions ≤ Spec.KEYGEN_COMPS) ∧
  (∀ h sk msg, (evalWithAnswerFn h ((f5Sub layout image).run .sign (sk, msg))).compressions ≤
    Spec.signCompBoundF h sk msg)

/-! ### Universal competition budget inequalities for `S = 2,846 B` -/

/-- Exact claimed signature size (`S = 2,846`). -/
theorem signature_bytes (layout : Layout) (image : Program → Riscv.Image) :
    (f5Sub layout image).sizes.signature = SIG_BYTES := rfl

/-- Keygen compression budget inequality: `357,887 ≤ 395,263`. -/
theorem keygen_comps_le_budget : Spec.KEYGEN_COMPS ≤ BUDGET_KEYGEN := by decide

/-- Maximum verification cycle ceiling permitted for `S = 2,846` (`2846 * 200 = 569,200`). -/
abbrev VERIFY_MAX_CYCLES : Nat := Spec.VERIFY_MAX_CYCLES

/-- Verification cycle ceiling inequality for any claimed `C ≤ 569,200`. -/
theorem verification_cycle_limit (layout : Layout) (image : Program → Riscv.Image)
    {C : Nat} (hC : C ≤ VERIFY_MAX_CYCLES) :
    C ≤ (f5Sub layout image).sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by
  change C ≤ 2846 * 200
  change C ≤ 569200 at hC
  omega

/-- Maximum verification compressions permitted for `S = 2,846` (`⌊4121 * 2846 / 5024⌋ = 2,334`). -/
abbrev VERIFY_MAX_COMPS : Nat := Spec.VERIFY_COMPS

/-- Verification compression ceiling inequality for any count `n ≤ 2,334`. -/
theorem verify_comps_le_limit (layout : Layout) (image : Program → Riscv.Image)
    {n : Nat} (hn : n ≤ VERIFY_MAX_COMPS) :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * n ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * (f5Sub layout image).sizes.signature := by
  change 5024 * n ≤ 4121 * 2846
  change n ≤ 2334 at hn
  omega

/-- Universal verification compression limit from a worst-case bound `≤ 2,334` compressions. -/
theorem verification_compression_limit_of_bound {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : ∀ h input, (evalWithAnswerFn h ((f5Sub layout image).run .verify input)).compressions ≤ VERIFY_MAX_COMPS) :
    (f5Sub layout image).VerificationCompressionLimit :=
  fun h input => verify_comps_le_limit layout image (hcomp h input)

/-- Universal verification termination from `VerificationCycles C` with `C ≤ 569,200`. -/
theorem verify_cycles_lt_limit {layout : Layout} {image : Program → Riscv.Image}
    {C : Nat} (hC : C ≤ VERIFY_MAX_CYCLES)
    (hcyc : (f5Sub layout image).VerificationCycles C) :
    ∀ h input, (evalWithAnswerFn h ((f5Sub layout image).run .verify input)).cycles < CYCLE_LIMIT :=
  fun h input => Nat.lt_of_le_of_lt ((hcyc h input).trans hC) (by decide)

/-! ### Exponential moment bounds for keygen and signing compressions -/

private theorem moment_of_bound (budget count : Nat) (positive : 0 < budget)
    (bound : count ≤ budget) :
    (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * count / budget) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  rw [← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by exact_mod_cast positive : (0 : ℝ) < budget)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (Nat.cast_nonneg _)

private theorem expectation_map {A B : Type} (p : ProbComp A) (f : A → B) (v : B → ENNReal) :
    expectedValue (f <$> p) v = expectedValue p (v ∘ f) := by
  rw [map_eq_bind_pure_comp, expectation_bind]
  simp only [Function.comp_def, expectation_pure]

private theorem expectation_if {A : Type} (p : ProbComp A) (event : A → Prop)
    [DecidablePred event] (a b : ENNReal) :
    expectedValue p (fun x => if event x then a else b) =
      Pr[event | p] * a + Pr[fun x => ¬event x | p] * b := by
  have he (x : A) : (if event x then a else b) =
      (if event x then 1 else 0) * a + (if ¬event x then 1 else 0) * b := by
    by_cases h : event x <;> simp [h]
  simp only [he, expectedValue_add, expectedValue_mul_const, expectedValue_ite_one]

private def scan (accept : BitVec 256 → Bool) : {n : Nat} → (Fin n → BitVec 256) → Nat
  | 0, _ => 0
  | _ + 1, g => if accept (g 0) then 1 else 1 + scan accept (fun i => g i.succ)

private theorem scan_eq_steps (accept : BitVec 256 → Bool) (pred : Nat → Bool)
    (n start : Nat) (g : Fin n → BitVec 256)
    (agree : ∀ i : Fin n, accept (g i) = pred (start + i.val)) :
    scan accept g = findCtrSteps pred n start := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [scan, findCtrSteps, show pred start = accept (g 0) from (agree 0).symm]
    split
    · rfl
    · congr 1
      apply ih
      intro i
      rw [agree i.succ]
      congr 1
      simp only [Fin.val_succ]
      omega

private def headTail (n : Nat) :
    BitVec 256 × (Fin n → BitVec 256) ≃ (Fin (n + 1) → BitVec 256) where
  toFun x := Fin.cons x.1 x.2
  invFun g := (g 0, fun i => g i.succ)
  left_inv x := by simp
  right_inv g := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

private noncomputable def stepBase : ENNReal :=
  ENNReal.ofReal (100000296145 / 100000000000)

/-- Tight MGF extra factors in units of `10^-4`: `[0.4870, 0.1868, 0.1818, 0.1464, 0.1390]`. -/
private def momentExtra : Option (Fin 4) → Nat
  | none => 4870
  | some l => ![1868, 1818, 1464, 1390] l

private noncomputable def extraCap (k : Option (Fin 4)) : ENNReal :=
  ENNReal.ofReal ((momentExtra k : ℝ) / 10000)

private noncomputable def momentCap (k : Option (Fin 4)) : ENNReal := 1 + extraCap k

private theorem fixed_point_bound (k : Option (Fin 4)) :
    stepBase * (1 + ENNReal.ofReal (badRate k) * extraCap k) ≤ momentCap k := by
  unfold stepBase momentCap extraCap
  rw [← ENNReal.ofReal_one,
    ← ENNReal.ofReal_mul (badRate_nonneg k),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg (badRate_nonneg k) (by positivity)),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 100000296145 / 100000000000),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  cases k with
  | none => norm_num [badRate, minAccept, momentExtra]
  | some l => fin_cases l <;> norm_num [badRate, minAccept, momentExtra]

/-- Truncated geometric moment by induction from `R[p + (1-p)K] ≤ K`. -/
private theorem scan_moment (k : Option (Fin 4)) (t : Target k) (n : Nat) :
    expectedValue ($ᵗ (Fin n → BitVec 256)) (fun g => stepBase ^ scan (accepts k t) g) ≤ momentCap k := by
  induction n with
  | zero =>
    apply expectedValue_le_of_le
    intro g
    simp [scan, momentCap]
  | succ n ih =>
    rw [expectation_eq_of_law (uniform_pair_equiv (headTail n)).symm, expectation_bind]
    let p : ProbComp (BitVec 256) := $ᵗ BitVec 256
    let good (a : BitVec 256) : Prop := accepts k t a = true
    let bad : ENNReal := Pr[fun a => ¬good a | p]
    have hmass : Pr[good | p] + bad = 1 := by
      simpa only [p, probFailure_uniformSample, tsub_zero] using probEvent_compl p good
    have hbad : bad ≤ ENNReal.ofReal (badRate k) := badProbability_le k t
    calc
      _ ≤ expectedValue p (fun a => if good a then stepBase else stepBase * momentCap k) := by
        apply expectedValue_mono
        intro a
        rw [expectation_bind]
        simp only [expectation_pure, headTail, Equiv.coe_fn_mk, scan, Fin.cons_zero, Fin.cons_succ]
        by_cases ha : good a
        · rw [if_pos ha]
          apply expectedValue_le_of_le
          intro g
          simp [show accepts k t a = true from ha]
        · rw [if_neg ha]
          have he : ∀ g : Fin n → BitVec 256,
              stepBase ^ (if accepts k t a = true then 1 else 1 + scan (accepts k t) g) =
                stepBase ^ scan (accepts k t) g * stepBase := by
            intro g
            rw [if_neg (show ¬accepts k t a = true from ha), pow_add, pow_one, mul_comm stepBase]
          simp_rw [he]
          rw [expectedValue_mul_const, mul_comm stepBase]
          exact mul_le_mul_left ih _
      _ = Pr[good | p] * stepBase + bad * (stepBase * momentCap k) := expectation_if p good _ _
      _ = stepBase * (1 + bad * extraCap k) := by
        rw [momentCap]
        calc
          _ = stepBase * ((Pr[good | p] + bad) + bad * extraCap k) := by ring
          _ = _ := by rw [hmass]
      _ ≤ _ := (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_left hbad _)) _).trans (fixed_point_bound k)

private theorem search_moment {k : Option (Fin 4)} (s : Search k) :
    expectedValue drawTable (fun f => stepBase ^ s.steps (extend ∅ f)) ≤ momentCap k := by
  have he (f : FinHash) : scan (accepts k s.target) (f ∘ s.coord) = s.steps (extend ∅ f) := by
    apply scan_eq_steps
    intro i
    rw [Nat.zero_add, Search.pred, s.answer_eq]
    rfl
  simp_rw [← he]
  change expectedValue drawTable ((fun g => stepBase ^ scan (accepts k s.target) g) ∘
    (fun f => f ∘ s.coord)) ≤ _
  rw [← expectation_map, expectation_eq_of_law s.uniform_trials]
  exact scan_moment k s.target _

private noncomputable def signExponent (count : Nat) : ℝ :=
  (COMPRESSION_TAIL_PARAMETER : ℝ) * count / BUDGET_SIGN

private noncomputable def detMoment : ENNReal := (2 : ENNReal) ^ signExponent SIGN_DET_COMPS

private theorem step_rpow_le : (2 : ENNReal) ^ signExponent 1 ≤ stepBase := by
  have he : (2 : ℝ) ^ ((16 : ℝ) / 3744996) ≤ 100000296145 / 100000000000 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    calc
      _ ≤ Real.exp (0.6931471808 * (16 / 3744996)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (by norm_num))
      _ ≤ 1 / (1 - 0.6931471808 * (16 / 3744996)) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  simpa only [stepBase, signExponent, COMPRESSION_TAIL_PARAMETER, BUDGET_SIGN, Nat.cast_ofNat,
    Nat.cast_one, mul_one, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal he

private theorem signExponent_add (a b : Nat) :
    signExponent (a + b) = signExponent a + signExponent b := by
  unfold signExponent
  rw [Nat.cast_add, mul_add, add_div]

private theorem sign_moment_pointwise (det steps count : Nat) (h : count ≤ det + steps) :
    (2 : ENNReal) ^ signExponent count ≤ (2 : ENNReal) ^ signExponent det * stepBase ^ steps := by
  have hmono : signExponent count ≤ signExponent (det + steps) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg _)
  have he : signExponent steps = signExponent 1 * (steps : ℝ) := by
    unfold signExponent
    push_cast
    ring
  calc
    _ ≤ (2 : ENNReal) ^ signExponent (det + steps) :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hmono
    _ = (2 : ENNReal) ^ signExponent det * ((2 : ENNReal) ^ signExponent 1) ^ steps := by
      rw [signExponent_add, ENNReal.rpow_add _ _ (by norm_num) (by finiteness), he,
        ENNReal.rpow_mul, ENNReal.rpow_natCast]
    _ ≤ _ := mul_le_mul_right (pow_le_pow_left' step_rpow_le _) _

private theorem detMoment_bound : detMoment ≤ ENNReal.ofReal ((2 : ℝ) ^ (14 : Nat) * (14598 / 10000)) := by
  have hsmall : Real.exp (37824 / 100000) ≤ 14598 / 10000 := by
    refine (Real.exp_bound' (x := 37824 / 100000) (by norm_num) (by norm_num) (n := 7) (by decide)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hfrac : Real.log 2 * ((16 : ℝ) * 3404593 / 3744996 - 14) ≤ 37824 / 100000 := by
    refine (mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (by norm_num)).trans ?_
    norm_num
  have he : (2 : ℝ) ^ ((16 : ℝ) * 3404593 / 3744996) ≤ (2 : ℝ) ^ (14 : Nat) * (14598 / 10000) := by
    have hs : (16 : ℝ) * 3404593 / 3744996 = (14 : ℝ) + ((16 : ℝ) * 3404593 / 3744996 - 14) := by ring
    rw [hs, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ (14 : ℝ) = (2 : ℝ) ^ (14 : Nat) from Real.rpow_natCast _ _,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hfrac).trans hsmall) (by positivity)
  simpa only [detMoment, signExponent, COMPRESSION_TAIL_PARAMETER, SIGN_DET_COMPS, BUDGET_SIGN,
    Nat.cast_ofNat, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    using ENNReal.ofReal_le_ofReal he

private def ftsPos (s : Search none) (h : Hash) : Position :=
  match s.ctr h with
  | none => ⟨0, by decide⟩
  | some ctr => (decodeHMsg (h (s.query ctr))).pos

private theorem ftsPos_congr (s : Search none) {h g : Hash}
    (he : ∀ q, hmsgDomain q → h q = g q) : ftsPos s h = ftsPos s g := by
  have hc : s.ctr h = s.ctr g := congrArg (fun p => findCtrAux p (trialCount none) 0) (s.pred_congr he)
  unfold ftsPos
  rw [hc]
  split
  · rfl
  · rw [he _ (s.domain _)]

attribute [local irreducible] findCtrSteps

private theorem wotsCalls_le (h : Hash) (sk : SecretKey) (t : Position) :
    signWotsCallsF h (skSeedOf sk) t.val ≤
      ∑ l : Fin 4, (wotsFor h sk l (layerIndex l t)).steps h := by
  let seed := skSeedOf sk
  let child : Fin 4 → BitVec 256
    | 0 => bgsRoot256F h seed (BitVec.ofNat 64 t.val)
    | 1 => xmssRoot256F h seed 0 (htTreeAddr t.val 0)
    | 2 => xmssRoot256F h seed 1 (htTreeAddr t.val 1)
    | 3 => xmssRoot256F h seed 2 (htTreeAddr t.val 2)
  let limit (l : Fin 4) (used : Nat) := (Kq + 1 - used) * step l
  let stop (l : Fin 4) (used : Nat) :=
    findWotsCtrF h l (htLeafIdx t.val l) (htTreeAddr t.val l) (child l)
      (htTargetF h seed t.val l) (limit l used)
  let pay (l : Fin 4) (used : Nat) := searchCalls (limit l used) (stop l used)
  have hpay (l : Fin 4) (used : Nat) : pay l used ≤ (wotsFor h sk l (layerIndex l t)).steps h := by
    let s := wotsFor h sk l (layerIndex l t)
    have hstop : stop l used = findCtrAux (s.pred h) (limit l used) 0 := by
      have hc : child l = childRoot h (skSeedOf sk) l (layerIndex l t).val :=
        (childRoot_layer h (skSeedOf sk) t l).symm
      change findWotsCtrF h l _ _ (child l) _ _ = _
      rw [hc, findWotsCtrF]
      exact congrArg (fun p => findCtrAux p (limit l used) 0) (layer_pred_eq h sk t l).symm
    change searchCalls (limit l used) (stop l used) ≤ findCtrSteps (s.pred h) (trialCount (some l)) 0
    rw [hstop, ← findCtrSteps_zero]
    exact findCtrSteps_mono_length (s.pred h) 0 (Nat.mul_le_mul_right (step l) (Nat.sub_le ..))
  simp only [Fin.sum_univ_four, Nat.add_assoc]
  change pay 0 0 + (match stop 0 0 with
    | none => 0
    | some c0 =>
      let q0 := c0 / step 0
      pay 1 q0 + (match stop 1 q0 with
        | none => 0
        | some c1 =>
          let q01 := q0 + c1 / step 1
          pay 2 q01 + (match stop 2 q01 with
            | none => 0
            | some c2 => pay 3 (q01 + c2 / step 2)))) ≤ _
  have h0 := hpay 0 0
  split
  · exact Nat.add_le_add h0 (Nat.zero_le _)
  · rename_i c0 _
    dsimp only
    have h1 := hpay 1 (c0 / step 0)
    split
    · exact Nat.add_le_add h0 (Nat.add_le_add h1 (Nat.zero_le _))
    · rename_i c1 _
      have h2 := hpay 2 (c0 / step 0 + c1 / step 1)
      split
      · exact Nat.add_le_add h0 (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.zero_le _)))
      · rename_i c2 _
        have h3 := hpay 3 (c0 / step 0 + c1 / step 1 + c2 / step 2)
        exact Nat.add_le_add h0 (Nat.add_le_add h1 (Nat.add_le_add h2 h3))

private theorem signCompBound_le_searches (h : Hash) (sk : SecretKey) (msg : Message) :
    let s := ftsFor h sk msg
    signCompBoundF h sk msg ≤ SIGN_DET_COMPS +
      (s.steps h + ∑ l : Fin 4, (wotsFor h sk l (layerIndex l (ftsPos s h))).steps h) := by
  let s := ftsFor h sk msg
  have hcost : searchCalls (FTS_MAX_CTR + 1) (s.ctr h) = s.steps h :=
    (findCtrSteps_zero _ _).symm
  change (match (s.ctr h).map (fun c => signWotsCallsF h (skSeedOf sk) (decodeHMsg (h (s.query c))).pos.val) with
    | none => KEYGEN_COMPS + 1 + searchCalls (FTS_MAX_CTR + 1) (s.ctr h)
    | some wots => SIGN_DET_COMPS + searchCalls (FTS_MAX_CTR + 1) (s.ctr h) + wots) ≤
      SIGN_DET_COMPS + (s.steps h + ∑ l : Fin 4, (wotsFor h sk l (layerIndex l (ftsPos s h))).steps h)
  rw [hcost]
  cases hc : s.ctr h with
  | none =>
    simp only [Option.map_none]
    have he : KEYGEN_COMPS + 1 ≤ SIGN_DET_COMPS := by decide
    exact (Nat.add_le_add_right he (s.steps h)).trans
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  | some c =>
    have hpos : ftsPos s h = (decodeHMsg (h (s.query c))).pos := by
      simp only [ftsPos, hc]
    rw [hpos]
    simpa only [Option.map_some, Nat.add_assoc] using
      Nat.add_le_add_left (Nat.add_le_add_left (wotsCalls_le h sk (decodeHMsg (h (s.query c))).pos) (s.steps h))
        SIGN_DET_COMPS

private theorem answer_fts_view (f a b : FinHash) {q : Query} (hq : hmsgDomain q) :
    extend ∅ (merge nonGrind f (merge hmsgDomain a b)) q = extend ∅ a q := by
  simp [answer_merge, hq, grindDomain_not_nonGrind (k := none) hq]

private theorem answer_wots_view (f a b : FinHash) (l : Fin 4) {q : Query} (hq : wotsDomain l q) :
    extend ∅ (merge nonGrind f (merge hmsgDomain a b)) q = extend ∅ b q := by
  simp [answer_merge, wots_not_hmsg hq, grindDomain_not_nonGrind (k := some l) hq]

private theorem sign_under_tables (f a b : FinHash) (sk : SecretKey) (msg : Message) :
    let s := ftsFor (extend ∅ f) sk msg
    let t := ftsPos s (extend ∅ a)
    signCompBoundF (extend ∅ (merge nonGrind f (merge hmsgDomain a b))) sk msg ≤
      SIGN_DET_COMPS + (s.steps (extend ∅ a) +
        ∑ l : Fin 4, (wotsFor (extend ∅ f) sk l (layerIndex l t)).steps (extend ∅ b)) := by
  dsimp only
  let full := extend ∅ (merge nonGrind f (merge hmsgDomain a b))
  have he (q : Query) : hmsgDomain q → full q = extend ∅ a q := answer_fts_view f a b
  have hf (s : Search none) : s.steps full = s.steps (extend ∅ a) :=
    congrArg (fun p => findCtrSteps p (trialCount none) 0) (s.pred_congr he)
  have hw (l : Fin 4) (s : Search (some l)) : s.steps full = s.steps (extend ∅ b) :=
    congrArg (fun p => findCtrSteps p (trialCount (some l)) 0)
      (s.pred_congr (fun _ => answer_wots_view f a b l))
  have h := signCompBound_le_searches full sk msg
  dsimp only at h
  change signCompBoundF full sk msg ≤ _
  have hs : ftsFor full sk msg = ftsFor (extend ∅ f) sk msg := ftsFor_merge f _ sk msg
  have ht (l : Fin 4) (t : Fin (layerPositions l)) :
      wotsFor full sk l t = wotsFor (extend ∅ f) sk l t := wotsFor_merge f _ sk l t
  rw [hs, ftsPos_congr _ he] at h
  simp only [ht, hf, hw] at h
  exact h

private theorem wots_product_moment (h : Hash) (sk : SecretKey) (t : Position) :
    expectedValue drawTable (fun b =>
      ∏ l : Fin 4, stepBase ^ (wotsFor h sk l (layerIndex l t)).steps (extend ∅ b)) ≤
      ∏ l : Fin 4, momentCap (some l) := by
  refine wots_domain_product _ _ (fun l f g he => ?_) (fun l => search_moment (wotsFor h sk l (layerIndex l t)))
  unfold Search.steps
  rw [Search.pred_congr (wotsFor h sk l (layerIndex l t)) he]

private theorem totalMoment_bound :
    (momentCap none * (∏ l : Fin 4, momentCap (some l))) * detMoment ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  refine (mul_le_mul_right detMoment_bound _).trans ?_
  have hreal :
      ((1 + 4870 / 10000 : ℝ) * ((1 + 1868 / 10000) * (1 + 1818 / 10000) *
        (1 + 1464 / 10000) * (1 + 1390 / 10000))) * (2 ^ (14 : Nat) * (14598 / 10000)) ≤ 2 ^ (16 : Nat) := by
    norm_num
  have hcast :
      (momentCap none * (∏ l : Fin 4, momentCap (some l))) *
        ENNReal.ofReal ((2 : ℝ) ^ (14 : Nat) * (14598 / 10000)) =
      ENNReal.ofReal (((1 + 4870 / 10000 : ℝ) * ((1 + 1868 / 10000) * (1 + 1818 / 10000) *
        (1 + 1464 / 10000) * (1 + 1390 / 10000))) * (2 ^ (14 : Nat) * (14598 / 10000))) := by
    rw [Fin.prod_univ_four]
    simp only [momentCap, extraCap, momentExtra, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Nat.cast_ofNat]
    repeat rw [← ENNReal.ofReal_one]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
  rw [hcast]
  simpa only [COMPRESSION_TAIL_PARAMETER, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hreal

private theorem signing_moment (sk : SecretKey) (msg : Message) :
    expectedValue drawTable (fun f => (2 : ENNReal) ^ signExponent (signCompBoundF (extend ∅ f) sk msg)) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  rw [expectation_merge nonGrind]
  refine (expectedValue_le_of_le drawTable (c := (momentCap none *
    (∏ l : Fin 4, momentCap (some l))) * detMoment) ?_).trans totalMoment_bound
  intro f
  rw [expectation_merge hmsgDomain]
  let s := ftsFor (extend ∅ f) sk msg
  let u (a : FinHash) : ENNReal := stepBase ^ s.steps (extend ∅ a)
  let v (a b : FinHash) : ENNReal :=
    ∏ l : Fin 4, stepBase ^ (wotsFor (extend ∅ f) sk l
      (layerIndex l (ftsPos s (extend ∅ a)))).steps (extend ∅ b)
  calc
    _ ≤ expectedValue drawTable (fun a =>
        expectedValue drawTable (fun b => v a b * (u a * detMoment))) := by
      apply expectedValue_mono
      intro a
      apply expectedValue_mono
      intro b
      have h := sign_under_tables f a b sk msg
      refine (sign_moment_pointwise _ _ _ h).trans_eq ?_
      change detMoment * stepBase ^ (_ + _) = v a b * (u a * detMoment)
      rw [pow_add]
      change detMoment * (u a * stepBase ^ _) = v a b * (u a * detMoment)
      rw [show v a b = stepBase ^ ∑ l : Fin 4,
          (wotsFor (extend ∅ f) sk l (layerIndex l (ftsPos s (extend ∅ a)))).steps (extend ∅ b) from
        Finset.prod_pow_eq_pow_sum _ _ _]
      simp only [mul_assoc, mul_comm]
      rfl
    _ ≤ _ := by
      simp_rw [expectedValue_mul_const]
      calc
        _ ≤ expectedValue drawTable (fun a =>
            (∏ l : Fin 4, momentCap (some l)) * (u a * detMoment)) := by
          apply expectedValue_mono
          intro a
          exact mul_le_mul_left (wots_product_moment _ _ _) _
        _ = (expectedValue drawTable u * (∏ l : Fin 4, momentCap (some l))) * detMoment := by
          simp_rw [← mul_assoc, mul_comm (∏ l : Fin 4, momentCap (some l)), expectedValue_mul_const]
        _ ≤ _ := mul_le_mul_left (mul_le_mul_left (search_moment s) _) _

private theorem honest_keygen_compressions {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (hcomp : F5CompressionBounds layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((f5Sub layout image).honest sk msg)).compressions .keygen ≤ BUDGET_KEYGEN := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk]
  split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Function.update_apply, reduceCtorEq, ↓reduceIte]
  all_goals exact (hcomp.1 h sk).trans keygen_comps_le_budget

private theorem honest_sign_compressions {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (hcomp : F5CompressionBounds layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((f5Sub layout image).honest sk msg)).compressions .sign ≤ signCompBoundF h sk msg := by
  simp only [Submission.honest, evalWithAnswerFn_bind, href.1 h sk]
  split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Function.update_apply, reduceCtorEq, ↓reduceIte]
  all_goals exact hcomp.2 h sk msg

attribute [local irreducible] signCompBoundF

private theorem honest_expectation {layout : Layout} {image : Program → Riscv.Image}
    (hbnd : F5QueriesBounded layout image) (sk : SecretKey) (msg : Message)
    (value : HonestResult → ENNReal) :
    expectedValue (withRandomOracle ((f5Sub layout image).honest sk msg)) value =
      expectedValue drawTable (fun f => value (evalWithAnswerFn (extend ∅ f) ((f5Sub layout image).honest sk msg))) := by
  rw [withRandomOracle, expectation_eq_of_law (eager _ (honest_bounded hbnd sk msg) ∅),
    expectation_bind]
  simp only [expectation_pure]

private theorem signExponent_mono {a b : Nat} (h : a ≤ b) : signExponent a ≤ signExponent b :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- **F139_2846 Compression Budgets:** keygen and signing satisfy `E[2^(16 * N_P / BUDGET_P)] ≤ 2^16`. -/
theorem f5_compressionBudgets {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (hcomp : F5CompressionBounds layout image)
    (hbnd : F5QueriesBounded layout image) : (f5Sub layout image).CompressionBudgets := by
  intro sk program budget hb
  rw [expectation_bind]
  apply expectedValue_le_of_le
  intro msg
  rw [honest_expectation hbnd]
  cases program <;> simp only [Program.budget, Option.some.injEq, reduceCtorEq] at hb
  · subst budget
    apply expectedValue_le_of_le
    intro f
    exact moment_of_bound _ _ (by decide) (honest_keygen_compressions href hcomp (extend ∅ f) sk msg)
  · subst budget
    refine (expectedValue_mono drawTable ?_).trans (signing_moment sk msg)
    intro f
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
      (signExponent_mono (honest_sign_compressions href hcomp (extend ∅ f) sk msg))

/-- Re-export of F139_2846 completeness alongside compression budgets. -/
theorem f5_completeness {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (hbnd : F5QueriesBounded layout image) :
    (f5Sub layout image).Completeness :=
  Completeness.f5_completeness href hbnd

end ShrincsGolfCandidate.F139_2846.Budgets
