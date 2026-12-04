import ShrincsGolfCandidate.W3.Prob.Budget
import ShrincsGolfCandidate.W3.Prob.RatesCp
import ShrincsGolfCandidate.W3.Prob.Completeness

/-!
# Wave 3 Honest-Run Compression Budgets and Completeness (`Submission` Certificates)

Proves directly from `Spec.Refines submission`:
* `compressionBudgets_of_refines_of` (and unconditional `compressionBudgets_of_refines` once wired):
  - `.keygen`: deterministic `KEYGEN_COMPRESSIONS = 326,911 ≤ BUDGET_KEYGEN = 395,263`.
  - `.sign`: 6-stage MGF composition (`hmsgGrind` + 5 `htLayerSign` layers) with early-abort
    monotonicity, giving `E[zSign ^ N_sign] ≤ zSign ^ 3,074,044 · G_CP · G_WOTS^5 ≤ 2^16`.
* `completeness_of_refines_of` (and unconditional `completeness_of_refines` once wired):
  - Direct bridge via `everyMessageSucceeds_eq_spec` + `specEveryMessageSucceeds_completeness`.
-/

namespace ShrincsGolfCandidate.W3.Res
open OracleComp OracleSpec ShrincsGolf OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Spec ShrincsGolfCandidate.W3.Prob
open scoped ENNReal NNReal

/-! ### 1. General `expectedValue` bind helpers -/

private theorem expectedValue_bind_le_of_support {α β : Type} (mx : ProbComp α)
    (my : α → ProbComp β) (g : β → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ x ∈ support mx, expectedValue (my x) g ≤ B) :
    expectedValue (mx >>= my) g ≤ B := by
  rw [expectedValue_bind]
  exact expectedValue_le_of_support h

private theorem expectedValue_bind_inSupport {α β : Type} (c : OracleComp HashSpec α)
    (σ : QueryCache HashSpec) (my : α × QueryCache HashSpec → ProbComp β)
    (g : β → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ r, InSupport c σ r → expectedValue (my r) g ≤ B) :
    expectedValue ((simulateQ HashSpec.randomOracle c).run σ >>= my) g ≤ B :=
  expectedValue_bind_le_of_support _ _ _ _ fun r hr => h r ⟨hr⟩

private theorem expectedValue_bind_mul_le {α β : Type} (mx : ProbComp α)
    (my : α → ProbComp β) (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (A B : ℝ≥0∞)
    (h₁ : expectedValue mx f ≤ A)
    (h₂ : ∀ x ∈ support mx, expectedValue (my x) g ≤ f x * B) :
    expectedValue (mx >>= my) g ≤ A * B := by
  rw [expectedValue_bind]
  calc expectedValue mx (fun x => expectedValue (my x) g)
      ≤ expectedValue mx (fun x => f x * B) := expectedValue_mono_of_support h₂
    _ = expectedValue mx f * B := expectedValue_mul_const _ _ _
    _ ≤ A * B := by gcongr

private theorem one_le_zSign_pow (n : ℕ) : (1 : ℝ≥0∞) ≤ zSign ^ n :=
  one_le_pow₀ zSign_ge_one

private theorem one_le_G_WOTS_pow (n : ℕ) : (1 : ℝ≥0∞) ≤ G_WOTS ^ n :=
  one_le_pow₀ G_WOTS_ge_one

private theorem one_le_mul_of_one_le {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  simpa using mul_le_mul' ha hb

/-! ### 2. Freshness predicates for single-signature MGF -/

/-- Every query with domain tag `t` is uncached in `σ`. -/
private def TagFresh (t : Byte) (σ : QueryCache HashSpec) : Prop :=
  ∀ q : Query, queryTag q = t → σ q = none

/-- Every `TAG_DIGESTC` query at hypertree layer `l` is uncached in `σ`. -/
private def LayerFresh (l : Fin 5) (σ : QueryCache HashSpec) : Prop :=
  ∀ (tr : BitVec 48) (lf : BitVec 16) (mr : Bytes 16) (c : Bytes 3),
    σ (qDigestC (layerByte l) tr lf mr c) = none

private theorem TagFresh.preserve {α : Type} {c : OracleComp HashSpec α} {t : Byte}
    {σ σ' : QueryCache HashSpec} {x : α}
    (h : TagFresh t σ) (hmem : InSupport c σ (x, σ'))
    (hav : ∀ q, queryTag q = t → AvoidsQuery q c) :
    TagFresh t σ' :=
  fun q hq => (hav q hq σ (x, σ') hmem.mem).trans (h q hq)

private theorem LayerFresh.preserve {α : Type} {c : OracleComp HashSpec α} {l : Fin 5}
    {σ σ' : QueryCache HashSpec} {x : α}
    (h : LayerFresh l σ) (hmem : InSupport c σ (x, σ'))
    (hav : ∀ tr lf mr ctr, AvoidsQuery (qDigestC (layerByte l) tr lf mr ctr) c) :
    LayerFresh l σ' :=
  fun tr lf mr ctr => (hav tr lf mr ctr σ (x, σ') hmem.mem).trans (h tr lf mr ctr)

/-! ### 3. Stage MGF bounds for `wotsGrind`, `hmsgGrind`, `htLayerSign`, `htSign`, `signTrace` -/

private theorem wotsGrind_mgf_le (l : Fin 5) (tr lf : Nat) (msgRoot : Bytes 16)
    (σ : QueryCache HashSpec) (hfresh : LayerFresh l σ) :
    expectedValue ((simulateQ HashSpec.randomOracle (wotsGrind l tr lf msgRoot)).run σ)
      (fun p => zSign ^ p.1.2) ≤ G_WOTS := by
  have hmap := wotsGrindLoop_map_eq_grind l tr lf msgRoot T_WOTS 0
  have hgrind := grind_mgf
    (fun k => qDigestC (layerByte l) (addr48 tr) (addr16 lf) msgRoot (BitVec.ofNat 24 k))
    wotsDigestGood zSign G_WOTS G_WOTS_ge_one wave3_wots_stage_cert
    T_WOTS 0 σ (injOnRange_qDigestC l tr lf msgRoot)
    (fun k _ => hfresh (addr48 tr) (addr16 lf) msgRoot (BitVec.ofNat 24 (0 + k)))
  have hev :
      expectedValue ((simulateQ HashSpec.randomOracle (wotsGrind l tr lf msgRoot)).run σ)
        (fun p => zSign ^ p.1.2) =
      expectedValue ((simulateQ HashSpec.randomOracle
          (grind (fun k => qDigestC (layerByte l) (addr48 tr) (addr16 lf) msgRoot
            (BitVec.ofNat 24 k)) wotsDigestGood T_WOTS 0)).run σ)
        (fun p => zSign ^ p.1.2) := by
    rw [← hmap, simulateQ_map, StateT.run_map, expectedValue_map]
    rfl
  rw [hev]
  exact hgrind

private theorem hmsgGrind_mgf_le
    (hbad_cp : badProb cpAccept ≤ ((1 - (1 : ℝ≥0) / 205400 : ℝ≥0) : ℝ≥0∞))
    (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4) (σ : QueryCache HashSpec)
    (hfresh : TagFresh TAG_HMSG σ) :
    expectedValue ((simulateQ HashSpec.randomOracle (hmsgGrind msg rlo rhi)).run σ)
      (fun p => zSign ^ p.1.2) ≤ G_CP := by
  have hmap := hmsgGrindLoop_map_eq_grind msg rlo rhi T_CPORS 0
  have hgrind := grind_mgf
    (fun k => qHmsg rlo (rhcOf rhi k) msg)
    cpAccept zSign G_CP G_CP_ge_one (wave3_cp_stage_cert hbad_cp)
    T_CPORS 0 σ (injOnRange_qHmsg msg rlo rhi)
    (fun k _ => hfresh _ (queryTag_qHmsg _ _ _))
  have hev :
      expectedValue ((simulateQ HashSpec.randomOracle (hmsgGrind msg rlo rhi)).run σ)
        (fun p => zSign ^ p.1.2) =
      expectedValue ((simulateQ HashSpec.randomOracle
          (grind (fun k => qHmsg rlo (rhcOf rhi k) msg) cpAccept T_CPORS 0)).run σ)
        (fun p => zSign ^ p.1.2) := by
    rw [← hmap, simulateQ_map, StateT.run_map, expectedValue_map]
    rfl
  rw [hev]
  exact hgrind

/-- Single-layer hypertree MGF step with early-abort monotonicity. -/
private theorem htLayerSign_mgf_step {β : Type}
    (sk : SecretKey) (l : Fin 5) (hp tr lf acc : Nat) (msgRoot : Bytes 16)
    (σ : QueryCache HashSpec)
    (cont : (Option (Bytes 16 × LayerSig hp) × Nat) × QueryCache HashSpec → ProbComp β)
    (g : β → ℝ≥0∞) (M_rest : ℝ≥0∞) (hM : 1 ≤ M_rest)
    (hfresh : ∀ l' : Fin 5, l.val ≤ l'.val → LayerFresh l' σ)
    (hnone : ∀ (trials : Nat) (σ_w : QueryCache HashSpec),
      expectedValue (cont ((none, trials), σ_w)) g ≤ zSign ^ (acc + trials))
    (hsome : ∀ (root : Bytes 16) (lsig : LayerSig hp) (trials : Nat) (σ' : QueryCache HashSpec),
      (∀ l' : Fin 5, l.val < l'.val → LayerFresh l' σ') →
      expectedValue (cont ((some (root, lsig), trials + xmssTreeCompressions hp), σ')) g ≤
        zSign ^ (acc + trials + xmssTreeCompressions hp) * M_rest) :
    expectedValue
      ((simulateQ HashSpec.randomOracle (htLayerSign l hp tr lf sk msgRoot)).run σ >>= cont) g ≤
      zSign ^ (acc + xmssTreeCompressions hp) * G_WOTS * M_rest := by
  unfold htLayerSign
  rw [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine le_trans (expectedValue_bind_mul_le
    ((simulateQ HashSpec.randomOracle (wotsGrind l tr lf msgRoot)).run σ)
    _
    (fun p : (Option (Bytes 3 × BitVec 256) × Nat) × QueryCache HashSpec => zSign ^ p.1.2)
    g
    G_WOTS
    (zSign ^ (acc + xmssTreeCompressions hp) * M_rest)
    (wotsGrind_mgf_le l tr lf msgRoot σ (hfresh l le_rfl)) ?_) ?_
  · intro p hp_raw
    rcases p with ⟨⟨digOpt, trials⟩, σ_w⟩
    dsimp only
    cases digOpt with
    | none =>
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        calc expectedValue (cont ((none, trials), σ_w)) g
            ≤ zSign ^ (acc + trials) := hnone trials σ_w
          _ = zSign ^ trials * (zSign ^ acc * 1 * 1) := by rw [pow_add]; ring
          _ ≤ zSign ^ trials * (zSign ^ acc * zSign ^ xmssTreeCompressions hp * M_rest) := by
              have h1 : (1 : ℝ≥0∞) ≤ zSign ^ xmssTreeCompressions hp := one_le_zSign_pow _
              gcongr
          _ = zSign ^ trials * (zSign ^ (acc + xmssTreeCompressions hp) * M_rest) := by
              rw [pow_add]
    | some w =>
        rcases w with ⟨wotsCtr, dig⟩
        dsimp only
        have hfresh_w : ∀ l' : Fin 5, l.val < l'.val → LayerFresh l' σ_w := fun l' hlt =>
          (hfresh l' (Nat.le_of_lt hlt)).preserve (c := wotsGrind l tr lf msgRoot) ⟨hp_raw⟩
            fun tr' lf' mr' c' =>
              avoidsQuery_wotsGrind_of_layer_ne (fun heq => by subst heq; omega)
                tr' lf' mr' c' tr lf msgRoot
        rw [simulateQ_bind, StateT.run_bind, bind_assoc]
        refine expectedValue_bind_inSupport
          (xmssTree l tr sk lf (some (wotsDigit dig)) hp 0) σ_w _ _ _ fun r hr => ?_
        rcases r with ⟨⟨root, auth, sigOpt⟩, σ'⟩
        dsimp only
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        have hfresh' : ∀ l' : Fin 5, l.val < l'.val → LayerFresh l' σ' := fun l' hlt =>
          (hfresh_w l' hlt).preserve hr fun _ _ _ _ =>
            avoidsQuery_xmssTree (notXmssTag_of_digestC (queryTag_qDigestC _ _ _ _ _))
              l tr sk lf (some (wotsDigit dig)) hp 0
        calc expectedValue (cont ((some (root, ⟨wotsCtr, sigOpt.getD (fun _ => 0#128), auth⟩),
                trials + xmssTreeCompressions hp), σ')) g
            ≤ zSign ^ (acc + trials + xmssTreeCompressions hp) * M_rest :=
              hsome root ⟨wotsCtr, sigOpt.getD (fun _ => 0#128), auth⟩ trials σ' hfresh'
          _ = zSign ^ trials * (zSign ^ (acc + xmssTreeCompressions hp) * M_rest) := by
              rw [show acc + trials + xmssTreeCompressions hp =
                trials + (acc + xmssTreeCompressions hp) by omega, pow_add]; ring
  · ring_nf; exact le_rfl

/-- Full 5-layer hypertree signing MGF bound starting from any layer-fresh cache `σ`. -/
private theorem htSign_mgf_le (sk : SecretKey) (pos : BitVec 43) (cpRoot : Bytes 16)
    (acc : Nat) (σ : QueryCache HashSpec) (hfresh : ∀ l : Fin 5, LayerFresh l σ) :
    expectedValue ((simulateQ HashSpec.randomOracle (htSign sk pos cpRoot)).run σ)
      (fun p => zSign ^ (acc + p.1.2)) ≤
      zSign ^ (acc + HT_SIGN_DET_COMPRESSIONS) * G_WOTS ^ 5 := by
  have hht_eq : HT_SIGN_DET_COMPRESSIONS =
      xmssTreeCompressions 9 + xmssTreeCompressions 9 + xmssTreeCompressions 9 +
        xmssTreeCompressions 8 + xmssTreeCompressions 8 := by
    unfold HT_SIGN_DET_COMPRESSIONS; ring
  have hbind :
      (simulateQ HashSpec.randomOracle (htSign sk pos cpRoot)).run σ =
      (simulateQ HashSpec.randomOracle (htSign sk pos cpRoot)).run σ >>= pure := by
    simp
  rw [hbind]
  unfold htSign
  rw [simulateQ_bind, StateT.run_bind, bind_assoc]
  -- Layer 0 (height 9)
  refine le_trans (htLayerSign_mgf_step sk 0 9 (layerTreeIdx pos 0) (layerLeafIdx pos 0) acc cpRoot σ
    _ (fun p : (Option HtSig × Nat) × QueryCache HashSpec => zSign ^ (acc + p.1.2))
    (zSign ^ (xmssTreeCompressions 9 + xmssTreeCompressions 9 +
        xmssTreeCompressions 8 + xmssTreeCompressions 8) * G_WOTS ^ 4)
    (one_le_mul_of_one_le (one_le_zSign_pow _) (one_le_G_WOTS_pow 4))
    (fun l' _ => hfresh l')
    (fun c0 σ0 => by simp [simulateQ_pure, StateT.run_pure, expectedValue_pure]) ?_) ?_
  · intro root0 s0 t0 σ0 hfresh0
    dsimp only
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    -- Layer 1 (height 9)
    refine le_trans (htLayerSign_mgf_step sk 1 9 (layerTreeIdx pos 1) (layerLeafIdx pos 1)
      (acc + (t0 + xmssTreeCompressions 9)) root0 σ0
      _ (fun p : (Option HtSig × Nat) × QueryCache HashSpec => zSign ^ (acc + p.1.2))
      (zSign ^ (xmssTreeCompressions 9 + xmssTreeCompressions 8 + xmssTreeCompressions 8) *
        G_WOTS ^ 3)
      (one_le_mul_of_one_le (one_le_zSign_pow _) (one_le_G_WOTS_pow 3))
      (fun l' hl' => hfresh0 l' (by omega))
      (fun c1 σ1 => by
        simp only [simulateQ_pure, StateT.run_pure, pure_bind, expectedValue_pure]
        rw [show acc + (t0 + xmssTreeCompressions 9 + c1) =
          acc + (t0 + xmssTreeCompressions 9) + c1 by omega]) ?_) ?_
    · intro root1 s1 t1 σ1 hfresh1
      dsimp only
      rw [simulateQ_bind, StateT.run_bind, bind_assoc]
      -- Layer 2 (height 9)
      refine le_trans (htLayerSign_mgf_step sk 2 9 (layerTreeIdx pos 2) (layerLeafIdx pos 2)
        (acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9)) root1 σ1
        _ (fun p : (Option HtSig × Nat) × QueryCache HashSpec => zSign ^ (acc + p.1.2))
        (zSign ^ (xmssTreeCompressions 8 + xmssTreeCompressions 8) * G_WOTS ^ 2)
        (one_le_mul_of_one_le (one_le_zSign_pow _) (one_le_G_WOTS_pow 2))
        (fun l' hl' => hfresh1 l' (by omega))
        (fun c2 σ2 => by
          simp only [simulateQ_pure, StateT.run_pure, pure_bind, expectedValue_pure]
          rw [show acc + (t0 + xmssTreeCompressions 9 + (t1 + xmssTreeCompressions 9) + c2) =
            acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9) + c2 by omega]) ?_) ?_
      · intro root2 s2 t2 σ2 hfresh2
        dsimp only
        rw [simulateQ_bind, StateT.run_bind, bind_assoc]
        -- Layer 3 (height 8)
        refine le_trans (htLayerSign_mgf_step sk 3 8 (layerTreeIdx pos 3) (layerLeafIdx pos 3)
          (acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9) +
            (t2 + xmssTreeCompressions 9)) root2 σ2
          _ (fun p : (Option HtSig × Nat) × QueryCache HashSpec => zSign ^ (acc + p.1.2))
          (zSign ^ xmssTreeCompressions 8 * G_WOTS)
          (one_le_mul_of_one_le (one_le_zSign_pow _) G_WOTS_ge_one)
          (fun l' hl' => hfresh2 l' (by omega))
          (fun c3 σ3 => by
            simp only [simulateQ_pure, StateT.run_pure, pure_bind, expectedValue_pure]
            rw [show acc + (t0 + xmssTreeCompressions 9 + (t1 + xmssTreeCompressions 9) +
                (t2 + xmssTreeCompressions 9) + c3) =
              acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9) +
                (t2 + xmssTreeCompressions 9) + c3 by omega]) ?_) ?_
        · intro root3 s3 t3 σ3 hfresh3
          dsimp only
          rw [simulateQ_bind, StateT.run_bind, bind_assoc]
          -- Layer 4 (height 8)
          refine le_trans (htLayerSign_mgf_step sk 4 8 (layerTreeIdx pos 4) (layerLeafIdx pos 4)
            (acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9) +
              (t2 + xmssTreeCompressions 9) + (t3 + xmssTreeCompressions 8)) root3 σ3
            _ (fun p : (Option HtSig × Nat) × QueryCache HashSpec => zSign ^ (acc + p.1.2))
            1 le_rfl
            (fun l' hl' => hfresh3 l' (by omega))
            (fun c4 σ4 => by
              simp only [simulateQ_pure, StateT.run_pure, pure_bind, expectedValue_pure]
              rw [show acc + (t0 + xmssTreeCompressions 9 + (t1 + xmssTreeCompressions 9) +
                  (t2 + xmssTreeCompressions 9) + (t3 + xmssTreeCompressions 8) + c4) =
                acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9) +
                  (t2 + xmssTreeCompressions 9) + (t3 + xmssTreeCompressions 8) + c4 by omega])
            (fun _ s4 t4 σ4 _ => by
              simp only [simulateQ_pure, StateT.run_pure, pure_bind, expectedValue_pure, mul_one]
              rw [show acc + (t0 + xmssTreeCompressions 9 + (t1 + xmssTreeCompressions 9) +
                  (t2 + xmssTreeCompressions 9) + (t3 + xmssTreeCompressions 8) +
                  (t4 + xmssTreeCompressions 8)) =
                acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9) +
                  (t2 + xmssTreeCompressions 9) + (t3 + xmssTreeCompressions 8) +
                  t4 + xmssTreeCompressions 8 by omega])) ?_
          rw [show acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9) +
              (t2 + xmssTreeCompressions 9) + (t3 + xmssTreeCompressions 8) +
              xmssTreeCompressions 8 =
            (acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9) +
              (t2 + xmssTreeCompressions 9) + t3 + xmssTreeCompressions 8) +
              xmssTreeCompressions 8 by omega, pow_add]
          ring_nf; exact le_rfl
        · rw [show acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9) +
              (t2 + xmssTreeCompressions 9) + xmssTreeCompressions 8 =
            (acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9) +
              t2 + xmssTreeCompressions 9) + xmssTreeCompressions 8 by omega,
            pow_add, pow_add]
          ring_nf; exact le_rfl
      · rw [show acc + (t0 + xmssTreeCompressions 9) + (t1 + xmssTreeCompressions 9) +
            xmssTreeCompressions 9 =
          (acc + (t0 + xmssTreeCompressions 9) + t1 + xmssTreeCompressions 9) +
            xmssTreeCompressions 9 by omega,
          pow_add, pow_add, pow_add]
        ring_nf; exact le_rfl
    · rw [show acc + (t0 + xmssTreeCompressions 9) + xmssTreeCompressions 9 =
          (acc + t0 + xmssTreeCompressions 9) + xmssTreeCompressions 9 by omega,
        pow_add, pow_add, pow_add, pow_add]
      ring_nf; exact le_rfl
  · rw [hht_eq, show acc + (xmssTreeCompressions 9 + xmssTreeCompressions 9 +
        xmssTreeCompressions 9 + xmssTreeCompressions 8 + xmssTreeCompressions 8) =
      (acc + xmssTreeCompressions 9) + (xmssTreeCompressions 9 + xmssTreeCompressions 9 +
        xmssTreeCompressions 8 + xmssTreeCompressions 8) by omega, pow_add]
    ring_nf; exact le_rfl

/-- Full `signTrace` MGF bound from any `TAG_HMSG`-fresh and layer-fresh cache `σ`. -/
private theorem signTrace_mgf_le
    (hbad_cp : badProb cpAccept ≤ ((1 - (1 : ℝ≥0) / 205400 : ℝ≥0) : ℝ≥0∞))
    (sk : SecretKey) (msg : Message) (σ : QueryCache HashSpec)
    (hhmsg : TagFresh TAG_HMSG σ) (hlay : ∀ l : Fin 5, LayerFresh l σ) :
    expectedValue ((simulateQ HashSpec.randomOracle (signTrace sk msg)).run σ)
      (fun p => zSign ^ p.1.compressions) ≤
      zSign ^ SIGN_DET_COMPRESSIONS * G_CP * G_WOTS ^ 5 := by
  unfold signTrace
  rw [simulateQ_bind, StateT.run_bind]
  refine expectedValue_bind_inSupport (hashR sk msg) σ _ _ _ fun r_R hr_R => ?_
  rcases r_R with ⟨⟨rlo, rhi⟩, σ_R⟩
  dsimp only
  have hhmsg_R : TagFresh TAG_HMSG σ_R :=
    hhmsg.preserve hr_R fun q hq => avoidsQuery_hashR sk msg (by rw [hq]; decide)
  have hlay_R : ∀ l : Fin 5, LayerFresh l σ_R := fun l =>
    (hlay l).preserve hr_R fun _ _ _ _ => avoidsQuery_hashR sk msg (by rw [queryTag_qDigestC]; decide)
  rw [simulateQ_bind, StateT.run_bind]
  refine le_trans (expectedValue_bind_mul_le
    ((simulateQ HashSpec.randomOracle (hmsgGrind msg rlo rhi)).run σ_R)
    _
    (fun p : (Option (Nat × BitVec 256) × Nat) × QueryCache HashSpec => zSign ^ p.1.2)
    (fun p : TraceResult (Bytes SIG_BYTES) × QueryCache HashSpec => zSign ^ p.1.compressions)
    G_CP
    (zSign ^ SIGN_DET_COMPRESSIONS * G_WOTS ^ 5)
    (hmsgGrind_mgf_le hbad_cp msg rlo rhi σ_R hhmsg_R) ?_) ?_
  · intro p hp_raw
    rcases p with ⟨⟨gOpt, cpTrials⟩, σ_cp⟩
    dsimp only
    cases gOpt with
    | none =>
        simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure]
        unfold SIGN_DET_COMPRESSIONS
        calc zSign ^ (R_COMPRESSIONS + cpTrials)
            = zSign ^ cpTrials * (zSign ^ R_COMPRESSIONS * 1 * 1) := by rw [pow_add]; ring
          _ ≤ zSign ^ cpTrials * (zSign ^ R_COMPRESSIONS *
                zSign ^ (CP_SIGN_COMPRESSIONS + HT_SIGN_DET_COMPRESSIONS) * G_WOTS ^ 5) := by
              gcongr
              · exact one_le_zSign_pow _
              · exact one_le_G_WOTS_pow 5
          _ = zSign ^ cpTrials *
                (zSign ^ (R_COMPRESSIONS + CP_SIGN_COMPRESSIONS + HT_SIGN_DET_COMPRESSIONS) *
                  G_WOTS ^ 5) := by
              rw [show R_COMPRESSIONS + CP_SIGN_COMPRESSIONS + HT_SIGN_DET_COMPRESSIONS =
                R_COMPRESSIONS + (CP_SIGN_COMPRESSIONS + HT_SIGN_DET_COMPRESSIONS) by omega,
                pow_add]; ring
    | some pw =>
        rcases pw with ⟨ctr, hmsgDig⟩
        dsimp only
        have hlay_cp : ∀ l : Fin 5, LayerFresh l σ_cp := fun l =>
          (hlay_R l).preserve (c := hmsgGrind msg rlo rhi) ⟨hp_raw⟩ fun _ _ _ _ =>
            avoidsQuery_hmsgGrind_of_tag msg rlo rhi (by rw [queryTag_qDigestC]; decide)
        rw [simulateQ_bind, StateT.run_bind]
        refine expectedValue_bind_inSupport
          (cpSign (hmsgPos hmsgDig) (cpSorted hmsgDig) sk) σ_cp _ _ _ fun r_f hr_f => ?_
        rcases r_f with ⟨⟨cpRoot, cpSig⟩, σ_f⟩
        dsimp only
        have hlay_f : ∀ l : Fin 5, LayerFresh l σ_f := fun l =>
          (hlay_cp l).preserve hr_f fun _ _ _ _ =>
            avoidsQuery_cpSign (notCpTag_of_digestC (queryTag_qDigestC _ _ _ _ _))
              (hmsgPos hmsgDig) (cpSorted hmsgDig) sk
        rw [simulateQ_bind, StateT.run_bind]
        have hht_le :
            expectedValue ((simulateQ HashSpec.randomOracle (htSign sk (hmsgPos hmsgDig) cpRoot)).run σ_f)
              (fun p => zSign ^ ((R_COMPRESSIONS + cpTrials + CP_SIGN_COMPRESSIONS) + p.1.2)) ≤
            zSign ^ cpTrials * (zSign ^ SIGN_DET_COMPRESSIONS * G_WOTS ^ 5) := by
          calc expectedValue _ _
              ≤ zSign ^ (R_COMPRESSIONS + cpTrials + CP_SIGN_COMPRESSIONS +
                  HT_SIGN_DET_COMPRESSIONS) * G_WOTS ^ 5 :=
                htSign_mgf_le sk (hmsgPos hmsgDig) cpRoot
                  (R_COMPRESSIONS + cpTrials + CP_SIGN_COMPRESSIONS) σ_f hlay_f
            _ = zSign ^ cpTrials * (zSign ^ SIGN_DET_COMPRESSIONS * G_WOTS ^ 5) := by
                unfold SIGN_DET_COMPRESSIONS
                rw [show R_COMPRESSIONS + cpTrials + CP_SIGN_COMPRESSIONS +
                    HT_SIGN_DET_COMPRESSIONS =
                  cpTrials + (R_COMPRESSIONS + CP_SIGN_COMPRESSIONS +
                    HT_SIGN_DET_COMPRESSIONS) by omega, pow_add]; ring
        refine le_trans ?_ hht_le
        rw [expectedValue_bind]
        refine expectedValue_mono _ fun p => ?_
        rcases p with ⟨⟨htOpt, htComp⟩, σ_ht⟩
        cases htOpt <;> simp [simulateQ_pure, StateT.run_pure, expectedValue_pure]
  · ring_nf; exact le_rfl

/-! ### 4. Per-program honest-run compression budgets -/

private theorem specHonest_keygen_budget (sk : SecretKey) (msg : Message) :
    expectedValue (withRandomOracle (specHonest sk msg))
      (fun r => (2 : ℝ≥0∞) ^
        ((COMPRESSION_TAIL_PARAMETER : ℝ) * (r.compressions .keygen : ℝ) / BUDGET_KEYGEN)) ≤
      (2 : ℝ≥0∞) ^ COMPRESSION_TAIL_PARAMETER := by
  change expectedValue (Prod.fst <$> (simulateQ HashSpec.randomOracle (specHonest sk msg)).run ∅) _ ≤ _
  rw [expectedValue_map]
  unfold specHonest keygenTrace
  simp only [bind_assoc, pure_bind]
  rw [simulateQ_bind, StateT.run_bind]
  refine expectedValue_bind_inSupport (keygenCore sk) ∅ _ _ _ fun r_kg _ => ?_
  rcases r_kg with ⟨pk, σ_kg⟩
  dsimp only
  rw [simulateQ_bind, StateT.run_bind]
  refine expectedValue_bind_inSupport (signTrace sk msg) σ_kg _ _ _ fun r_sg _ => ?_
  rcases r_sg with ⟨sg, σ_sg⟩
  dsimp only
  cases hopt : sg.output with
  | none =>
      simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure]
      have hupd : Function.update
          (Function.update (fun _ : Program => 0) .keygen KEYGEN_COMPRESSIONS)
          .sign sg.compressions .keygen = KEYGEN_COMPRESSIONS := by
        simp [Function.update]
      rw [hupd]
      exact wave3_keygen_budget_numeric
  | some sig =>
      rw [simulateQ_bind, StateT.run_bind]
      refine expectedValue_bind_inSupport (verifyTrace msg pk sig) σ_sg _ _ _ fun r_v _ => ?_
      rcases r_v with ⟨v, σ_v⟩
      simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure]
      have hupd : Function.update
          (Function.update
            (Function.update (fun _ : Program => 0) .keygen KEYGEN_COMPRESSIONS)
            .sign sg.compressions)
          .verify v.compressions .keygen = KEYGEN_COMPRESSIONS := by
        simp [Function.update]
      rw [hupd]
      exact wave3_keygen_budget_numeric

private theorem specHonest_sign_budget
    (hbad_cp : badProb cpAccept ≤ ((1 - (1 : ℝ≥0) / 205400 : ℝ≥0) : ℝ≥0∞))
    (sk : SecretKey) (msg : Message) :
    expectedValue (withRandomOracle (specHonest sk msg))
      (fun r => (2 : ℝ≥0∞) ^
        ((COMPRESSION_TAIL_PARAMETER : ℝ) * (r.compressions .sign : ℝ) / BUDGET_SIGN)) ≤
      (2 : ℝ≥0∞) ^ COMPRESSION_TAIL_PARAMETER := by
  have hfun :
      (fun r : HonestResult => (2 : ℝ≥0∞) ^
        ((COMPRESSION_TAIL_PARAMETER : ℝ) * (r.compressions .sign : ℝ) / BUDGET_SIGN)) =
      (fun r : HonestResult => zSign ^ r.compressions .sign) :=
    funext fun r => (zSign_pow_eq (r.compressions .sign)).symm
  rw [hfun]
  change expectedValue (Prod.fst <$> (simulateQ HashSpec.randomOracle (specHonest sk msg)).run ∅) _ ≤ _
  rw [expectedValue_map]
  unfold specHonest keygenTrace
  simp only [bind_assoc, pure_bind]
  rw [simulateQ_bind, StateT.run_bind]
  refine expectedValue_bind_inSupport (keygenCore sk) ∅ _ _ _ fun r_kg hr_kg => ?_
  rcases r_kg with ⟨pk, σ_kg⟩
  dsimp only
  have hhmsg_kg : TagFresh TAG_HMSG σ_kg :=
    TagFresh.preserve (fun _ _ => rfl) hr_kg fun q hq =>
      avoidsQuery_keygenCore (notXmssTag_of_hmsg hq) sk
  have hlay_kg : ∀ l : Fin 5, LayerFresh l σ_kg := fun l =>
    LayerFresh.preserve (fun _ _ _ _ => rfl) hr_kg fun _ _ _ _ =>
      avoidsQuery_keygenCore (notXmssTag_of_digestC (queryTag_qDigestC _ _ _ _ _)) sk
  rw [simulateQ_bind, StateT.run_bind]
  refine le_trans ?_
    ((signTrace_mgf_le hbad_cp sk msg σ_kg hhmsg_kg hlay_kg).trans wave3_sign_budget_numeric)
  rw [expectedValue_bind]
  refine expectedValue_mono _ fun p => ?_
  rcases p with ⟨sg, σ_sg⟩
  dsimp only
  cases sg.output with
  | none =>
      simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure]
      simp [Function.update]
  | some sig =>
      rw [simulateQ_bind, StateT.run_bind]
      refine expectedValue_bind_le_of_support _ _ _ _ fun r_v _ => ?_
      rcases r_v with ⟨v, σ_v⟩
      simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure]
      simp [Function.update]

/-! ### 5. Parameterized public certificate theorems from `Spec.Refines submission` -/

theorem compressionBudgets_of_refines_of
    (hbad_cp : badProb cpAccept ≤ ((1 - (1 : ℝ≥0) / 205400 : ℝ≥0) : ℝ≥0∞))
    {submission : Submission} (href : Refines submission) :
    submission.CompressionBudgets := by
  intro sk program budget hbudget
  rw [expectedValue_bind]
  refine expectedValue_le_of_le ($ᵗ Message : ProbComp Message) fun msg => ?_
  rw [honest_eq_specHonest href sk msg]
  cases program with
  | keygen =>
      simp only [Program.budget, Option.some.injEq] at hbudget
      subst hbudget
      exact specHonest_keygen_budget sk msg
  | sign =>
      simp only [Program.budget, Option.some.injEq] at hbudget
      subst hbudget
      exact specHonest_sign_budget hbad_cp sk msg
  | verify =>
      simp [Program.budget] at hbudget

/-- **Wave 3 Compression Budgets (`Submission.CompressionBudgets`)** from `Refines submission`. -/
theorem compressionBudgets_of_refines {submission : Submission} (href : Refines submission) :
    submission.CompressionBudgets :=
  compressionBudgets_of_refines_of badProb_cpAccept_le_nnreal href

theorem completeness_of_refines_of
    (hhon : HonestVerifyContract)
    (hbad_cp : badProb cpAccept ≤ ENNReal.ofReal (1 - 1 / 205400))
    {submission : Submission} (href : Refines submission) :
    submission.Completeness := by
  intro sk
  rw [everyMessageSucceeds_eq_spec href sk]
  exact specEveryMessageSucceeds_completeness_of hhon hbad_cp sk

/-- **Wave 3 Completeness (`Submission.Completeness`)** from `Refines submission`. -/
theorem completeness_of_refines {submission : Submission} (href : Refines submission) :
    submission.Completeness := by
  intro sk
  rw [everyMessageSucceeds_eq_spec href sk]
  exact specEveryMessageSucceeds_completeness sk

end ShrincsGolfCandidate.W3.Res
